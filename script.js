'use strict';
/* ================= ENGINE (no DOM access) ================= */
const SUITS = ['H', 'D', 'C', 'S'];
const RANKS = ['A', '2', '3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K'];
const SYM = { H: '♥', D: '♦', C: '♣', S: '♠' };
const SUIT_NAME = { H: 'Hearts', D: 'Diamonds', C: 'Clubs', S: 'Spades' };
const RANK_NAME = { A: 'Ace', J: 'Jack', Q: 'Queen', K: 'King', JOKER: 'Joker' };
const TARGET = 2100;
const CARDS = {};          // immutable registry: id -> {id, suit, rank}
let G = null;              // single source of truth

const pname = i => `Player ${i + 1}`;
const isWild = c => c.rank === '2' || c.rank === 'JOKER';
const rankPos = r => (r === 'A' ? 1 : r === 'J' ? 11 : r === 'Q' ? 12 : r === 'K' ? 13 : +r);
const posRank = p => (p === 1 || p === 14 ? 'A' : p === 11 ? 'J' : p === 12 ? 'Q' : p === 13 ? 'K' : String(p));
const cardName = c => (c.rank === 'JOKER' ? 'Joker' : `${RANK_NAME[c.rank] || c.rank} of ${SUIT_NAME[c.suit]}`);
function cardPoints(c) {
  if (c.rank === 'JOKER') return 50;
  if (c.rank === '2' || c.rank === 'A') return 20;
  return rankPos(c.rank) >= 8 ? 10 : 5;
}

function createDeck() {
  const ids = [];
  for (let d = 1; d <= 2; d++) {
    for (const s of SUITS) for (const r of RANKS) { const id = `d${d}-${s}-${r}`; CARDS[id] = { id, suit: s, rank: r }; ids.push(id); }
    for (let j = 1; j <= 2; j++) { const id = `d${d}-JK-${j}`; CARDS[id] = { id, suit: null, rank: 'JOKER' }; ids.push(id); }
  }
  return ids;
}
function shuffle(a) {
  for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; }
  return a;
}
const me = () => G.players[G.currentPlayer];
function res(ok, message) { G.message = message; return { ok, message }; }
const fail = reason => ({ ok: false, reason });

/* ---------- meld solving ---------- */
function solveSet(cards) {
  const nat = cards.filter(c => !isWild(c)), wild = cards.length - nat.length;
  if (nat.length < 2) return fail('A meld needs at least two natural cards.');
  if (nat.some(c => c.rank !== nat[0].rank)) return fail('A set needs natural cards of the same rank.');
  if (wild * 2 > nat.length) return fail('Too many wild cards: at most one wild per two natural cards.');
  const slots = [...nat, ...cards.filter(isWild)].map(c => ({ id: c.id, as: nat[0].rank, wild: isWild(c) }));
  return { ok: true, kind: 'set', suit: null, rank: nat[0].rank, slots };
}
function solveSequence(cards) {
  const others = cards.filter(c => !isWild(c));
  if (others.length < 1) return fail('A meld needs at least two natural cards.');
  const suit = others[0].suit;
  if (others.some(c => c.suit !== suit)) return fail('A sequence needs natural cards of one suit.');
  const twos = cards.filter(c => c.rank === '2' && c.suit === suit);
  const rest = cards.filter(c => isWild(c));
  let reason = 'These cards do not form a valid sequence.';
  for (const useTwo of twos.length ? [true, false] : [false]) {
    for (const high of [false, true]) {
      const nat = others.map(c => ({ c, p: c.rank === 'A' && high ? 14 : rankPos(c.rank) }));
      let wilds = rest.slice();
      if (useTwo) { nat.push({ c: twos[0], p: 2 }); wilds = wilds.filter(c => c !== twos[0]); }
      const ps = nat.map(n => n.p);
      if (new Set(ps).size !== ps.length) { reason = 'A sequence cannot repeat a rank.'; continue; }
      if (nat.length < 2) { reason = 'A meld needs at least two natural cards.'; continue; }
      if (wilds.length * 2 > nat.length) { reason = 'Too many wild cards: at most one wild per two natural cards.'; continue; }
      const lo = Math.min(...ps), hi = Math.max(...ps), max = high ? 14 : 13;
      const gaps = hi - lo + 1 - nat.length;
      if (wilds.length < gaps) { reason = 'The gaps in this sequence cannot be filled.'; continue; }
      const extra = wilds.length - gaps, up = Math.min(extra, max - hi), down = extra - up;
      if (lo - down < 1) { reason = 'A sequence cannot wrap around or run past the ace.'; continue; }
      const at = new Map(nat.map(n => [n.p, n.c])), slots = [];
      for (let p = lo - down; p <= hi + up; p++) {
        const c = at.get(p) || wilds.shift();
        slots.push({ id: c.id, as: posRank(p), wild: !at.has(p) });
      }
      return { ok: true, kind: 'sequence', suit, rank: null, slots };
    }
  }
  return fail(reason);
}
function solveMeld(cards, kind) {
  if (kind === 'set') return solveSet(cards);
  if (kind === 'sequence') return solveSequence(cards);
  const s = solveSet(cards); if (s.ok) return s;
  const q = solveSequence(cards); if (q.ok) return q;
  const nat = cards.filter(c => !isWild(c));
  return new Set(nat.map(c => c.rank)).size <= 1 ? s : q;
}
const ownsSet = (pi, rank) => G.players[pi].melds.some(id => G.melds[id].kind === 'set' && G.melds[id].rank === rank);
function validNew(cards, pi) {
  const s = solveMeld(cards);
  return s.ok && !(s.kind === 'set' && ownsSet(pi, s.rank));
}
function canUseTop(pi, topId) {
  const p = G.players[pi], top = CARDS[topId];
  for (const mid of p.melds) {
    const m = G.melds[mid];
    if (solveMeld([...m.slots.map(s => CARDS[s.id]), top], m.kind).ok) return true;
  }
  const h = p.hand.map(i => CARDS[i]);
  for (let i = 0; i < h.length; i++) for (let j = i + 1; j < h.length; j++) {
    if (validNew([top, h[i], h[j]], pi)) return true;
    for (let k = j + 1; k < h.length; k++) if (validNew([top, h[i], h[j], h[k]], pi)) return true;
  }
  return false;
}

/* ---------- setup & rounds ---------- */
const newPlayer = total => ({ hand: [], stash: [], stashTaken: false, melds: [], total });
function newGame() {
  G = { status: 'inRound', round: 0, startingPlayer: 1, currentPlayer: 0, phase: 'handover',
    drawPile: [], discardPile: [], players: [newPlayer(0), newPlayer(0)], melds: {}, nextMeldId: 1,
    turn: { mustUse: null }, roundResult: null, winner: null, message: '' };
  startRound();
}
function startRound() {
  const deck = shuffle(createDeck());
  G.round++; G.startingPlayer = 1 - G.startingPlayer; G.currentPlayer = G.startingPlayer;
  G.players = G.players.map(p => newPlayer(p.total));
  G.players.forEach(p => { p.hand = deck.splice(0, 15); p.stash = deck.splice(0, 11); });
  G.drawPile = deck; G.discardPile = []; G.melds = {}; G.roundResult = null;
  G.turn = { mustUse: null }; G.phase = 'handover'; G.status = 'inRound';
  return res(true, `Round ${G.round} begins. ${pname(G.currentPlayer)} goes first.`);
}
function nextRound() {
  if (!G || G.status !== 'roundEnd') return res(false, 'The round is still in progress.');
  return startRound();
}
function revealHand() {
  if (!G || G.status !== 'inRound' || G.phase !== 'handover') return res(false, 'Nothing to reveal.');
  G.phase = 'draw';
  const top = G.discardPile.at(-1);
  if (!G.drawPile.length && !(top && canUseTop(G.currentPlayer, top))) {
    endRound(null);
    return res(true, 'The draw pile is empty and the discard pile cannot be taken, so the round ends.');
  }
  return res(true, `${pname(G.currentPlayer)}: draw a card or take the discard pile.`);
}

/* ---------- turn actions (all validate; return {ok, message}) ---------- */
function guard(phase) {
  if (!G || G.status !== 'inRound') return 'The round is not in progress.';
  if (G.phase === 'handover') return 'Reveal your hand first.';
  if (phase && G.phase !== phase) return phase === 'draw' ? 'You have already drawn this turn.' : 'Draw a card or take the discard pile first.';
  return null;
}
function checkHandIds(ids) {
  if (!Array.isArray(ids) || !ids.length) return 'Select at least one card first.';
  if (new Set(ids).size !== ids.length) return 'Duplicate cards selected.';
  if (ids.some(id => !me().hand.includes(id))) return 'Those cards are not in your hand.';
  return null;
}
const removeFromHand = ids => { me().hand = me().hand.filter(id => !ids.includes(id)); };

function drawFromPile() {
  const e = guard('draw'); if (e) return res(false, e);
  if (!G.drawPile.length) return res(false, 'The draw pile is empty. Take the discard pile if you can.');
  me().hand.push(G.drawPile.pop()); G.phase = 'play';
  return res(true, 'You drew a card. Meld if you wish, then discard to end your turn.');
}
function takeDiscardPile() {
  const e = guard('draw'); if (e) return res(false, e);
  if (!G.discardPile.length) return res(false, 'The discard pile is empty.');
  const top = G.discardPile.at(-1);
  if (!canUseTop(G.currentPlayer, top)) return res(false, 'You can only take the discard pile if its top card can be used in a legal meld right now (with your hand or existing melds).');
  me().hand.push(...G.discardPile); G.discardPile = []; G.turn.mustUse = top; G.phase = 'play';
  return res(true, `You took the discard pile. Use the ${cardName(CARDS[top])} in a meld before discarding.`);
}
function afterHandChange(msg) {
  const p = me();
  if (p.hand.length === 0) {
    if (!p.stashTaken) {
      p.hand = p.stash; p.stash = []; p.stashTaken = true;
      return res(true, `${msg} Your hand is empty, so you picked up your stash. Keep playing, then discard.`);
    }
    endRound(G.currentPlayer);
    return res(true, `${pname(G.currentPlayer)} went out!`);
  }
  return res(true, msg);
}
function createMeld(ids) {
  const e = guard('play'); if (e) return res(false, e);
  const err = checkHandIds(ids); if (err) return res(false, err);
  if (ids.length < 3) return res(false, 'A new meld needs at least three cards.');
  const s = solveMeld(ids.map(i => CARDS[i]));
  if (!s.ok) return res(false, s.reason);
  if (s.kind === 'set' && ownsSet(G.currentPlayer, s.rank)) return res(false, 'You already have a set of that rank. Extend it instead.');
  const id = 'm' + G.nextMeldId++;
  G.melds[id] = { id, owner: G.currentPlayer, kind: s.kind, suit: s.suit, rank: s.rank, slots: s.slots };
  me().melds.push(id); removeFromHand(ids);
  if (ids.includes(G.turn.mustUse)) G.turn.mustUse = null;
  return afterHandChange('Meld created.');
}
function extendMeld(meldId, ids) {
  const e = guard('play'); if (e) return res(false, e);
  const m = G.melds[meldId];
  if (!m || m.owner !== G.currentPlayer) return res(false, 'Select one of your own melds to extend.');
  const err = checkHandIds(ids); if (err) return res(false, err);
  const s = solveMeld([...m.slots.map(x => CARDS[x.id]), ...ids.map(i => CARDS[i])], m.kind);
  if (!s.ok) return res(false, 'Cannot extend: ' + s.reason);
  m.slots = s.slots; removeFromHand(ids);
  if (ids.includes(G.turn.mustUse)) G.turn.mustUse = null;
  return afterHandChange('Meld extended.');
}
function discard(cardId) {
  const e = guard('play'); if (e) return res(false, e);
  if (!cardId || !me().hand.includes(cardId)) return res(false, 'Select exactly one card from your hand to discard.');
  if (G.turn.mustUse) return res(false, 'You must use the discard pile\'s top card in a meld before discarding.');
  removeFromHand([cardId]); G.discardPile.push(cardId);
  const who = G.currentPlayer, p = me(), name = cardName(CARDS[cardId]);
  if (p.hand.length === 0) {
    if (p.stashTaken) { endRound(who); return res(true, `${pname(who)} discarded the ${name} and went out!`); }
    p.hand = p.stash; p.stash = []; p.stashTaken = true;
    endTurn();
    return res(true, `${pname(who)} discarded the ${name} and picked up their stash.`);
  }
  endTurn();
  return res(true, `${pname(who)} discarded the ${name}.`);
}
function endTurn() { G.currentPlayer = 1 - G.currentPlayer; G.phase = 'handover'; G.turn = { mustUse: null }; }

/* ---------- scoring ---------- */
function endRound(out) {
  const per = G.players.map((p, i) => {
    let melded = 0, clean = 0, dirty = 0;
    p.melds.forEach(mid => {
      const m = G.melds[mid];
      m.slots.forEach(s => { melded += cardPoints(CARDS[s.id]); });
      if (m.slots.length >= 7) (m.slots.some(s => s.wild) ? dirty++ : clean++);
    });
    const buraco = clean * 500 + dirty * 300, outBonus = out === i ? 100 : 0;
    const deduct = [...p.hand, ...p.stash].reduce((a, id) => a + cardPoints(CARDS[id]), 0);
    const round = melded + buraco + outBonus - deduct;
    p.total += round;
    return { melded, clean, dirty, buraco, outBonus, deduct, round, total: p.total };
  });
  G.roundResult = { goneOut: out, per };
  G.phase = 'handover'; G.status = 'roundEnd';
  const t = G.players.map(p => p.total);
  if (Math.max(...t) >= TARGET && t[0] !== t[1]) { G.winner = t[0] > t[1] ? 0 : 1; G.status = 'gameOver'; }
}

/* ---------- views (the only data the UI may read) ---------- */
function meldView(m) {
  const cards = m.slots.map(s => ({ ...CARDS[s.id], as: s.as, wild: s.wild }));
  return { id: m.id, owner: m.owner, kind: m.kind, suit: m.suit, rank: m.rank, cards,
    buraco: cards.length >= 7 ? (cards.some(c => c.wild) ? 'dirty' : 'clean') : null };
}
function getPublicView() {
  return {
    status: G.status, round: G.round, currentPlayer: G.currentPlayer, phase: G.phase,
    drawCount: G.drawPile.length, discardCount: G.discardPile.length,
    discardTop: G.discardPile.length ? { ...CARDS[G.discardPile.at(-1)] } : null,
    mustUse: G.turn.mustUse, message: G.message, winner: G.winner, roundResult: G.roundResult,
    players: G.players.map((p, i) => ({ name: pname(i), total: p.total, handCount: p.hand.length,
      stashCount: p.stash.length, stashTaken: p.stashTaken, melds: p.melds.map(id => meldView(G.melds[id])) }))
  };
}
function getPrivateView(pi) {
  if (!G || G.status !== 'inRound' || G.phase === 'handover' || pi !== G.currentPlayer) return null;
  const p = G.players[pi];
  return { hand: p.hand.map(id => ({ ...CARDS[id] })), stashCount: p.stash.length, stashTaken: p.stashTaken };
}

/* ---------- hand arrangement (never a game action) ---------- */
const canArrange = () => G && G.status === 'inRound' && G.phase !== 'handover';
function reorderHand(cardId, toIndex) {
  if (!canArrange()) return false;
  const h = me().hand, i = h.indexOf(cardId);
  if (i < 0) return false;
  h.splice(i, 1); h.splice(Math.max(0, Math.min(toIndex, h.length)), 0, cardId);
  return true;
}
function moveCard(cardId, delta) {
  if (!canArrange()) return false;
  const h = me().hand, i = h.indexOf(cardId), j = i + delta;
  if (i < 0 || j < 0 || j >= h.length) return false;
  [h[i], h[j]] = [h[j], h[i]]; return true;
}
function sortHand(mode) {
  if (!canArrange()) return false;

  const suitOrder = ['H', 'C', 'D', 'S'];
  const k = id => {
    const c = CARDS[id];
    const s = c.suit ? suitOrder.indexOf(c.suit) : 4;
    const r = c.rank === 'JOKER' ? 99 : rankPos(c.rank);
    return mode === 'suit' ? s * 100 + r : r * 10 + s;
  };

  me().hand.sort((a, b) => k(a) - k(b));
  return true;
}

/* ================= VIEW ================= */
const $ = id => document.getElementById(id);
function h(tag, props = {}, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(props)) {
    if (k === 'class') e.className = v;
    else if (k.startsWith('on')) e.addEventListener(k.slice(2), v);
    else if (v !== false && v != null) e.setAttribute(k, v === true ? '' : v);
  }
  for (const kid of kids.flat()) if (kid != null) e.append(kid);
  return e;
}
let sel = [], selMeld = null;

function cardEl(c, o = {}) {
  const joker = c.rank === 'JOKER', red = c.suit === 'H' || c.suit === 'D';
  const kids = joker ? [h('span', { class: 'rk' }, '★'), h('span', { class: 'st' }, 'JK')]
    : [h('span', { class: 'rk' }, c.rank), h('span', { class: 'st' }, SYM[c.suit])];
  if (o.as) kids.push(h('span', { class: 'as' }, '=' + o.as));
  const cls = 'card ' + (joker ? 'joker' : red ? 'red' : 'black') + (o.selected ? ' selected' : '');
  const name = cardName(c) + (o.as ? ` (acting as ${o.as})` : '');
  if (o.static) return h('span', { class: cls, role: 'img', 'aria-label': name }, kids);
  return h('button', { class: cls, type: 'button', 'aria-pressed': String(!!o.selected),
    'aria-label': name + (o.selected ? ', selected' : ''), ...(o.props || {}) }, kids);
}
function meldEl(m, v) {
  const own = m.owner === v.currentPlayer && v.status === 'inRound' && v.phase === 'play';
  const label = (m.kind === 'set' ? `Set of ${m.rank}s` : `Sequence ${SYM[m.suit]}`) +
    (m.buraco ? ` · ${m.buraco === 'clean' ? 'Clean' : 'Dirty'} Buraco` : '');
  const body = [h('span', { class: 'meld-label' }, label),
    h('span', { class: 'meld-cards' }, m.cards.map(c => cardEl(c, { static: true, as: c.wild ? c.as : null })))];
  const cls = 'meld' + (m.buraco ? ' buraco' : '');
  if (!own) return h('div', { class: cls, role: 'group', 'aria-label': `${label}, ${m.cards.length} cards` }, body);
  const on = m.id === selMeld;
  return h('button', { class: cls + ' selectable' + (on ? ' selected' : ''), type: 'button', 'aria-pressed': String(on),
    'aria-label': `${label}, ${m.cards.length} cards. Select to extend.`,
    onclick: () => { selMeld = on ? null : m.id; renderAll(); } }, body);
}
function dragProps(c) {
  return {
    draggable: 'true',
    ondragstart: e => { e.dataTransfer.setData('text/plain', c.id); e.dataTransfer.effectAllowed = 'move'; },
    ondragover: e => e.preventDefault(),
    ondrop: e => {
      e.preventDefault(); e.stopPropagation();
      const p = getPrivateView(G.currentPlayer);
      if (p) { reorderHand(e.dataTransfer.getData('text/plain'), p.hand.findIndex(x => x.id === c.id)); renderAll(); }
    }
  };
}
function resultsTable(v) {
  const rows = [['Cards melded', p => p.melded], ['Buraco bonus', p => p.buraco], ['Going-out bonus', p => p.outBonus],
    ['Unmelded cards (deducted)', p => -p.deduct], ['Round score', p => p.round], ['Total score', p => p.total]];
  return h('table', { class: 'results' },
    h('thead', {}, h('tr', {}, h('th', {}, 'Score'), v.players.map(p => h('th', {}, p.name)))),
    h('tbody', {}, rows.map(([l, f]) => h('tr', {}, h('th', { scope: 'row' }, l), v.roundResult.per.map(p => h('td', {}, String(f(p))))))));
}
let shown = null;
function setOverlay(id, on) {
  const e = $(id); if (e.hidden === !on) return;
  e.hidden = !on; if (on) e.querySelector('button').focus();
}

function renderAll() {
  const v = getPublicView(), cur = v.currentPlayer, live = v.status === 'inRound';
  const priv = getPrivateView(cur);
  if (priv) sel = sel.filter(id => priv.hand.some(c => c.id === id)); else { sel = []; selMeld = null; }
  $('scoreboard').replaceChildren(...v.players.map((p, i) => h('div', { class: 'score' + (live && i === cur ? ' active' : ''), 'aria-current': live && i === cur ? 'true' : null },
    h('strong', {}, p.name), ` ${p.total} / ${TARGET}`,
    h('small', {}, ` · ${p.handCount} in hand · stash ${p.stashTaken ? 'taken' : p.stashCount + ' face-down'}`))));
  $('turn-info').textContent = live ? `Round ${v.round} · ${v.players[cur].name}'s turn` + (v.phase === 'draw' ? ' · draw' : v.phase === 'play' ? ' · meld & discard' : '') : `Round ${v.round}`;
  $('status').textContent = v.message;
  $('draw-pile').replaceChildren(h('span', { class: 'card back', 'aria-hidden': 'true' }), h('span', {}, `${v.drawCount} cards`));
  $('discard-pile').replaceChildren(v.discardTop ? cardEl(v.discardTop, { static: true }) : h('span', { class: 'card empty' }), h('span', {}, `${v.discardCount} cards`));
  [0, 1].forEach(i => $('melds-' + i).replaceChildren(h('h2', {}, `${v.players[i].name}'s melds`),
    ...(v.players[i].melds.length ? v.players[i].melds.map(m => meldEl(m, v)) : [h('p', { class: 'muted' }, 'No melds yet')])));
  const handBox = $('hand');
  if (priv) {
    $('hand-title').textContent = `${v.players[cur].name}'s hand (${priv.hand.length})`;
    $('stash-info').textContent = priv.stashTaken ? 'Stash taken.' : `Stash: ${priv.stashCount} cards, face-down.`;
    handBox.replaceChildren(...priv.hand.map(c => cardEl(c, { selected: sel.includes(c.id), props: {
      ...dragProps(c), onclick: () => { sel = sel.includes(c.id) ? sel.filter(x => x !== c.id) : [...sel, c.id]; renderAll(); } } })));
  } else { $('hand-title').textContent = 'Hand hidden'; $('stash-info').textContent = ''; handBox.replaceChildren(); }
  $('controls').hidden = !priv;
  // overlays
  $('pass-title').textContent = `Pass the device to ${v.players[cur].name}`;
  $('pass-msg').textContent = v.message;
  $('btn-reveal').textContent = `I'm ${v.players[cur].name} – show my hand`;
  if (v.status === 'roundEnd') {
    $('re-title').textContent = v.roundResult.goneOut === null ? `Round ${v.round} over: draw pile exhausted` : `Round ${v.round} over: ${v.players[v.roundResult.goneOut].name} went out`;
    $('re-table').replaceChildren(resultsTable(v));
  }
  if (v.status === 'gameOver') {
    $('go-title').textContent = `🏆 ${v.players[v.winner].name} wins the game!`;
    $('go-table').replaceChildren(resultsTable(v));
  }
  setOverlay('pass', live && v.phase === 'handover');
  setOverlay('round-end', v.status === 'roundEnd');
  setOverlay('game-over', v.status === 'gameOver');
}

/* ================= CONTROLLER ================= */
function run(fn, ...args) {
  const r = fn(...args);
  if (r.ok) { sel = []; if (fn !== drawFromPile && fn !== takeDiscardPile) selMeld = null; }
  renderAll();
}
function moveSel(d) {
  const p = getPrivateView(G.currentPlayer); if (!p) return;
  const order = p.hand.map(c => c.id).filter(id => sel.includes(id));
  for (const id of d < 0 ? order : order.reverse()) if (!moveCard(id, d)) break;
  renderAll();
}
function startNewGame() { sel = []; selMeld = null; newGame(); renderAll(); }

$('act-draw').onclick = () => run(drawFromPile);
$('act-take').onclick = () => run(takeDiscardPile);
$('act-meld').onclick = () => run(createMeld, sel.slice());
$('act-extend').onclick = () => run(extendMeld, selMeld, sel.slice());
$('act-discard').onclick = () => run(discard, sel.length === 1 ? sel[0] : null);
$('act-clear').onclick = () => { sel = []; selMeld = null; renderAll(); };
$('mv-left').onclick = () => moveSel(-1);
$('mv-right').onclick = () => moveSel(1);
$('sort-suit').onclick = () => { sortHand('suit'); renderAll(); };
$('sort-rank').onclick = () => { sortHand('rank'); renderAll(); };
$('btn-reveal').onclick = () => run(revealHand);
$('btn-next').onclick = () => run(nextRound);
$('btn-again').onclick = startNewGame;
$('btn-new').onclick = () => { if (confirm('Start a new game? Current progress will be lost.')) startNewGame(); };
$('btn-rules').onclick = () => { $('rules').hidden = false; $('rules-close').focus(); };
$('rules-close').onclick = () => { $('rules').hidden = true; $('btn-rules').focus(); };
document.addEventListener('keydown', e => { if (e.key === 'Escape' && !$('rules').hidden) $('rules-close').click(); });
$('hand').addEventListener('dragover', e => e.preventDefault());
$('hand').addEventListener('drop', e => { e.preventDefault(); reorderHand(e.dataTransfer.getData('text/plain'), 1e9); renderAll(); });

startNewGame();
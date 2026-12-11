// ==UserScript==
// @name         Reading Glasses
// @namespace    local
// @version      2.4.0
// @description  board reader
// @match        https://*.chess.com/*
// @run-at       document-idle
// @grant        none
// @connect      hiraku-v20-ts.vercel.app
// ==/UserScript==

(function () {
  'use strict';

  const DEPTH = 9;
  const MAX_NODES = 1500000;
  const PM_DEPTH = 6;
  const PM_MAX_NODES = 300000;
  const HIRAKU_API = 'https://hiraku-v20-ts.vercel.app';

  const VAL = { p: 100, n: 320, b: 330, r: 500, q: 900, k: 20000 };
  const PST = {
    p: [0,0,0,0,0,0,0,0, 50,50,50,50,50,50,50,50, 10,10,20,30,30,20,10,10, 5,5,10,25,25,10,5,5, 0,0,0,20,20,0,0,0, 5,-5,-10,0,0,-10,-5,5, 5,10,10,-20,-20,10,10,5, 0,0,0,0,0,0,0,0],
    n: [-50,-40,-30,-30,-30,-30,-40,-50, -40,-20,0,0,0,0,-20,-40, -30,0,10,15,15,10,0,-30, -30,5,15,20,20,15,5,-30, -30,0,15,20,20,15,0,-30, -30,5,10,15,15,10,5,-30, -40,-20,0,5,5,0,-20,-40, -50,-40,-30,-30,-30,-30,-40,-50],
    b: [-20,-10,-10,-10,-10,-10,-10,-20, -10,0,0,0,0,0,0,-10, -10,0,5,10,10,5,0,-10, -10,5,5,10,10,5,5,-10, -10,0,10,10,10,10,0,-10, -10,10,10,10,10,10,10,-10, -10,5,0,0,0,0,5,-10, -20,-10,-10,-10,-10,-10,-10,-20],
    r: [0,0,0,0,0,0,0,0, 5,10,10,10,10,10,10,5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, -5,0,0,0,0,0,0,-5, 0,0,0,5,5,0,0,0],
    q: [-20,-10,-10,-5,-5,-10,-10,-20, -10,0,0,0,0,0,0,-10, -10,0,5,5,5,5,0,-10, -5,0,5,5,5,5,0,-5, 0,0,5,5,5,5,0,-5, -10,5,5,5,5,5,0,-10, -10,0,5,0,0,0,0,-10, -20,-10,-10,-5,-5,-10,-10,-20],
    k: [-30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30, -30,-40,-40,-50,-50,-40,-40,-30, -20,-30,-30,-40,-40,-30,-30,-20, -10,-20,-20,-20,-20,-20,-20,-10, 20,20,0,0,0,20,20,20, 20,30,10,0,0,10,30,20]
  };

  const opp = c => (c === 'w' ? 'b' : 'w');
  const boardKey = (b, s, ep, cast) => b.map(x => (x ? x.c + x.p : '.')).join('') + s + (ep ?? '-') + (cast ?? '-');

  function genMoves(state) {
    const { b, side, ep, castle } = state;
    const moves = [];
    const dirs = {
      n: [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]],
      k: [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]],
      b: [[-1,-1],[-1,1],[1,-1],[1,1]],
      r: [[-1,0],[1,0],[0,-1],[0,1]],
      q: [[-1,-1],[-1,1],[1,-1],[1,1],[-1,0],[1,0],[0,-1],[0,1]]
    };
    for (let sq = 0; sq < 64; sq++) {
      const p = b[sq]; if (!p || p.c !== side) continue;
      const r = sq >> 3, f = sq & 7;
      if (p.p === 'p') {
        const dir = side === 'w' ? -1 : 1;
        const start = side === 'w' ? 6 : 1;
        const rankPromo = side === 'w' ? 0 : 7;
        const fwd = sq + dir * 8;
        if (fwd >= 0 && fwd < 64 && !b[fwd]) {
          if ((fwd >> 3) === rankPromo) {
            for (const pr of ['q','r','b','n']) moves.push({ from: sq, to: fwd, promo: pr, cap: false });
          } else {
            moves.push({ from: sq, to: fwd, cap: false });
            if (r === start) {
              const dbl = sq + dir * 16;
              if (!b[dbl]) moves.push({ from: sq, to: dbl, double: true, cap: false });
            }
          }
        }
        for (const df of [-1, 1]) {
          const tf = f + df; if (tf < 0 || tf > 7) continue;
          const t = (r + dir) * 8 + tf; if (t < 0 || t > 63) continue;
          if (b[t] && b[t].c !== side) {
            if ((t >> 3) === rankPromo) {
              for (const pr of ['q','r','b','n']) moves.push({ from: sq, to: t, promo: pr, cap: true, captured: b[t].p });
            } else {
              moves.push({ from: sq, to: t, cap: true, captured: b[t].p });
            }
          } else if (ep === t) {
            moves.push({ from: sq, to: t, cap: true, captured: 'p', ep: true });
          }
        }
      } else {
        for (const [dr, df] of dirs[p.p]) {
          let rr = r + dr, ff = f + df;
          while (rr >= 0 && rr < 8 && ff >= 0 && ff < 8) {
            const t = rr * 8 + ff;
            if (!b[t]) moves.push({ from: sq, to: t, cap: false });
            else {
              if (b[t].c !== side) moves.push({ from: sq, to: t, cap: true, captured: b[t].p });
              break;
            }
            if (p.p === 'n' || p.p === 'k') break;
            rr += dr; ff += df;
          }
        }
      }
    }
    if (castle) {
      if (side === 'w') {
        if (castle.includes('K') && !b[61] && !b[62] && b[60]?.p === 'k' && b[63]?.p === 'r' && !inCheck(b, 'w')) {
          moves.push({ from: 60, to: 62, castle: 'K', cap: false });
        }
        if (castle.includes('Q') && !b[59] && !b[58] && !b[57] && b[60]?.p === 'k' && b[56]?.p === 'r' && !inCheck(b, 'w')) {
          moves.push({ from: 60, to: 58, castle: 'Q', cap: false });
        }
      } else {
        if (castle.includes('k') && !b[5] && !b[6] && b[4]?.p === 'k' && b[7]?.p === 'r' && !inCheck(b, 'b')) {
          moves.push({ from: 4, to: 6, castle: 'k', cap: false });
        }
        if (castle.includes('q') && !b[3] && !b[2] && !b[1] && b[4]?.p === 'k' && b[0]?.p === 'r' && !inCheck(b, 'b')) {
          moves.push({ from: 4, to: 2, castle: 'q', cap: false });
        }
      }
    }
    return moves.filter(m => !inCheck(applyMove(state, m).b, side));
  }

  function inCheck(b, side) {
    let kingSq = -1;
    for (let i = 0; i < 64; i++) if (b[i]?.p === 'k' && b[i].c === side) { kingSq = i; break; }
    if (kingSq < 0) return false;
    const e = opp(side), r = kingSq >> 3, f = kingSq & 7;
    for (const [dr, df] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]]) {
      const rr = r + dr, ff = f + df;
      if (rr < 0 || rr > 7 || ff < 0 || ff > 7) continue;
      const p = b[rr * 8 + ff];
      if (p && p.c === e && p.p === 'n') return true;
    }
    const pdir = side === 'w' ? -1 : 1;
    for (const df of [-1, 1]) {
      const rr = r + pdir, ff = f + df;
      if (rr < 0 || rr > 7 || ff < 0 || ff > 7) continue;
      const p = b[rr * 8 + ff];
      if (p && p.c === e && p.p === 'p') return true;
    }
    const slide = [[[-1,0],[1,0],'r'], [[0,-1],[0,1],'r'], [[-1,-1],[1,1],'b'], [[-1,1],[1,-1],'b']];
    for (const [set, , kind] of slide) {
      for (const [dr, df] of set) {
        let rr = r + dr, ff = f + df;
        while (rr >= 0 && rr < 8 && ff >= 0 && ff < 8) {
          const p = b[rr * 8 + ff];
          if (p) { if (p.c === e && (p.p === kind || p.p === 'q')) return true; break; }
          rr += dr; ff += df;
        }
      }
    }
    for (const [dr, df] of [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]]) {
      const rr = r + dr, ff = f + df;
      if (rr < 0 || rr > 7 || ff < 0 || ff > 7) continue;
      const p = b[rr * 8 + ff];
      if (p && p.c === e && p.p === 'k') return true;
    }
    return false;
  }

  function applyMove(state, m) {
    const nb = state.b.slice();
    const p = nb[m.from];
    nb[m.from] = null;
    if (m.ep) nb[m.to + (p.c === 'w' ? 8 : -8)] = null;
    nb[m.to] = m.promo ? { p: m.promo, c: p.c } : { p: p.p, c: p.c };
    if (m.castle) {
      if (m.castle === 'K') { nb[61] = nb[63]; nb[63] = null; }
      if (m.castle === 'Q') { nb[59] = nb[56]; nb[56] = null; }
      if (m.castle === 'k') { nb[5] = nb[7]; nb[7] = null; }
      if (m.castle === 'q') { nb[3] = nb[0]; nb[0] = null; }
    }
    let nEp = null;
    if (m.double) nEp = (m.from + m.to) / 2;
    let nCastle = state.castle || '';
    if (p.p === 'k') nCastle = nCastle.replace(/[KQ]/g, '').replace(/[kq]/g, '');
    if (m.from === 63 || m.to === 63) nCastle = nCastle.replace('K', '');
    if (m.from === 56 || m.to === 56) nCastle = nCastle.replace('Q', '');
    if (m.from === 7  || m.to === 7)  nCastle = nCastle.replace('k', '');
    if (m.from === 0  || m.to === 0)  nCastle = nCastle.replace('q', '');
    return { b: nb, side: opp(p.c), ep: nEp, castle: nCastle };
  }

  function evaluate(state, oppModel) {
    const b = state.b, side = state.side;
    let score = 0;
    for (let sq = 0; sq < 64; sq++) {
      const p = b[sq]; if (!p) continue;
      const idx = p.c === 'w' ? sq : 63 - sq;
      const base = VAL[p.p] + (PST[p.p]?.[idx] || 0);
      score += (p.c === side ? base : -base);
    }
    if (oppModel) score += oppModel.bias(state);
    return score;
  }

  class Engine {
    constructor(depth, maxNodes) {
      this.depth = depth;
      this.maxNodes = maxNodes;
      this.tt = new Map();
      this.killers = [[], [], []];
      this.history = new Map();
      this.nodes = 0;
    }
    moveKey(m) { return m.from + '-' + m.to + (m.promo || ''); }

    search(state, depth, alpha, beta, ply) {
      if (this.nodes > this.maxNodes) return evaluate(state, this.oppModel);
      if (depth === 0) return evaluate(state, this.oppModel);
      this.nodes++;
      const key = boardKey(state.b, state.side, state.ep, state.castle) + '|' + depth;
      const hit = this.tt.get(key);
      if (hit !== undefined) return hit;
      const moves = genMoves(state);
      if (!moves.length) return inCheck(state.b, state.side) ? -30000 + ply : 0;
      const ks = new Set((this.killers[ply] || []).map(m => this.moveKey(m)));
      moves.sort((a, c) => {
        if (a.cap && !c.cap) return -1;
        if (!a.cap && c.cap) return 1;
        if (a.cap && c.cap) return (VAL[c.captured] || 0) - (VAL[a.captured] || 0);
        if (ks.has(this.moveKey(a)) && !ks.has(this.moveKey(c))) return -1;
        return (this.history.get(this.moveKey(c)) || 0) - (this.history.get(this.moveKey(a)) || 0);
      });
      let best = -Infinity;
      for (const m of moves) {
        const child = applyMove(state, m);
        const s = -this.search(child, depth - 1, -beta, -alpha, ply + 1);
        if (s > best) best = s;
        if (s > alpha) alpha = s;
        if (alpha >= beta) {
          if (!m.cap) {
            this.killers[ply] = [m, ...(this.killers[ply] || [])].slice(0, 2);
            this.history.set(this.moveKey(m), (this.history.get(this.moveKey(m)) || 0) + depth * depth);
          }
          break;
        }
      }
      this.tt.set(key, best);
      return best;
    }

    bestMove(state, oppModel) {
      this.oppModel = oppModel;
      this.nodes = 0;
      const root = genMoves(state);
      if (!root.length) return null;
      let alpha = -Infinity;
      let ranked = [];
      for (let d = 1; d <= this.depth; d++) {
        const scores = [];
        for (const m of root) {
          const child = applyMove(state, m);
          const s = -this.search(child, d - 1, -Infinity, -alpha, 1);
          scores.push({ move: m, score: s });
          if (s > alpha) alpha = s;
        }
        scores.sort((a, c) => c.score - a.score);
        ranked = scores;
        alpha = scores[0].score - 50;
      }
      return { top: ranked };
    }
  }

  class OpponentModel {
    constructor() {
      this.w = { tactical: 1.0, endgame: 1.0 };
      this.obs = { times: [], blunders: 0, moves: 0, endgameMoves: 0 };
    }
    observe({ elapsedMs, hisBestScore, ply }) {
      if (elapsedMs > 0 && elapsedMs < 60000) this.obs.times.push(elapsedMs);
      this.obs.moves++;
      if (ply > 60) this.obs.endgameMoves++;
      if (hisBestScore !== undefined && hisBestScore < -150) this.obs.blunders++;
      const n = Math.max(1, this.obs.moves);
      const br = Math.min(0.4, this.obs.blunders / n);
      const eg = this.obs.endgameMoves / n;
      this.w.tactical = 1.0 + br * 0.8;
      this.w.endgame  = 1.0 + (0.6 - eg) * 0.7;
    }
    medianMoveTime() {
      const a = [...this.obs.times].sort((x, y) => x - y);
      return a.length ? a[Math.floor(a.length / 2)] : 1200;
    }
    bias(state) {
      const b = state.b;
      let material = 0;
      for (let i = 0; i < 64; i++) if (b[i]) material += VAL[b[i].p] * (b[i].c === state.side ? 1 : -1);
      let nonPawn = 0;
      for (let i = 0; i < 64; i++) if (b[i] && b[i].p !== 'p' && b[i].p !== 'k') nonPawn++;
      let bonus = 0;
      if (nonPawn <= 6 && material > 100) bonus += 40 * (this.w.endgame - 1);
      if (nonPawn >= 8) bonus += 30 * (this.w.tactical - 1);
      return bonus;
    }
  }

  function thinkTime({ isForced, ply, model }) {
    if (isForced) return 90 + Math.random() * 120;
    if (ply < 10) return 180 + Math.random() * 420;
    const median = model?.medianMoveTime?.() || 1200;
    const base = Math.min(900, median * (0.55 + Math.random() * 1.0));
    const fat = Math.random() < 0.05 ? 900 + Math.random() * 1400 : 0;
    return Math.round(base + fat);
  }
  function maybeDropSecond(scored) {
    if (!scored || scored.length < 3) return scored?.[0];
    const [a, b] = scored;
    if (a.score - b.score > 400 && Math.random() < 0.07) return b;
    return a;
  }
  function humanTap(el) {
    if (!el) return;
    const r = el.getBoundingClientRect();
    const x = r.left + r.width  * (0.35 + Math.random() * 0.30);
    const y = r.top  + r.height * (0.35 + Math.random() * 0.30);
    const base = { bubbles: true, cancelable: true, view: window, button: 0, pointerId: 1, isPrimary: true };
    el.dispatchEvent(new PointerEvent('pointerdown', { ...base, clientX: x, clientY: y, buttons: 1 }));
    el.dispatchEvent(new PointerEvent('pointerup',   { ...base, clientX: x, clientY: y, buttons: 0 }));
    el.dispatchEvent(new MouseEvent('mousedown',     { ...base, clientX: x, clientY: y, buttons: 1 }));
    el.dispatchEvent(new MouseEvent('mouseup',       { ...base, clientX: x, clientY: y, buttons: 0 }));
    el.dispatchEvent(new MouseEvent('click',         { ...base, clientX: x, clientY: y, buttons: 0 }));
  }

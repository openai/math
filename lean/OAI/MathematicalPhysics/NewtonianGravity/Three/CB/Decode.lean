module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Programs
public import OAI.MathematicalPhysics.NewtonianGravity.Rev.LMT.Tour
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Machine
import Mathlib.Order.Filter.Finite

set_option backward.isDefEq.respectTransparency false

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Tour

open Rev Source Function

variable {V F G : ℕ → Type}

private abbrev Pair (V : ℕ → Type) (w : ℕ) := V w × V w
private abbrev State (V : ℕ → Type) (w : ℕ) := Pair V w × Pair V w

section

/-! ### Backward walking with a delay -/

variable (d : Dial V) {n : ℕ} (f : V n → V n)

open Classical

private def cross (z : Pair V n) :=
  if LMT.Adj f z.1 z.2 then z.swap else z

private theorem cross_cross (z) : cross f (cross f z) = z := by
  unfold cross
  by_cases h : LMT.Adj f z.1 z.2
  · rw [ite_eq_left h, ite_eq_left (show LMT.Adj f z.swap.1 z.swap.2 from h.symm)]
    exact Prod.swap_swap _
  · rw [ite_eq_right h, ite_eq_right h]

private def spin (z : Pair V n) : Pair V n :=
  Prod.map id (d.inc n) (cross f z)

private theorem spin_eq : spin d f = LMT.step f (d.inc n) := by
  funext z
  unfold spin cross LMT.step
  split <;> rfl

private def unspin (z : Pair V n) : Pair V n :=
  cross f (z.1, (d.inc n).symm z.2)

private theorem unspin_spin (z) : unspin d f (spin d f z) = z := by
  change cross f ((cross f z).1, (d.inc n).symm (d.inc n (cross f z).2)) = z
  rw [Equiv.symm_apply_apply, Prod.eta, cross_cross]

private theorem spin_unspin (z) : spin d f (unspin d f z) = z := by
  rw [spin, unspin, cross_cross]
  exact Prod.ext rfl ((d.inc n).apply_symm_apply _)

private abbrev delay : Dial (Pair V) := d.prod d

-- Reversible loop body: take a tour step (backwards) if delay count is zero,
-- then increment delay count if now at a root.
private def hop (s : State V n) : State V n :=
  let z := if s.2 = (delay d).zero n then unspin d f s.1 else s.1
  (z, if f z.1 = z.1 then (delay d).inc n s.2 else s.2)

private def unhop (s : State V n) : State V n :=
  let a := if f s.1.1 = s.1.1 then ((delay d).inc n).symm s.2 else s.2
  (if a = (delay d).zero n then spin d f s.1 else s.1, a)

private theorem unhop_hop (s) : unhop d f (hop d f s) = s := by
  let z := if s.2 = (delay d).zero n then unspin d f s.1 else s.1
  have h (a : Pair V n) (b) :
      unhop d f (a, if f a.1 = a.1 then (delay d).inc n b else b) =
        (if b = (delay d).zero n then spin d f a else a, b) := by
    by_cases ha : f a.1 = a.1 <;> simp only [unhop, ha, ↓reduceIte, Equiv.symm_apply_apply]
  change unhop d f (z, if f z.1 = z.1 then (delay d).inc n s.2 else s.2) = s
  rw [h]
  unfold z
  split
  · rw [spin_unspin]
  · rfl

/-- Once stopped (positive delay count), continue incrementing the delay. -/
private theorem pause (z : Pair V n) (hz : f z.1 = z.1) (i k : ℕ)
    (hi : 0 < i) (hs : i + k ≤ (delay d).N n) :
    ((hop d f)^[k] (z, (delay d).showAt n i)).1 = z := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have ne := (delay d).showAt_ne_zero n hi (show i < _ from
      (Nat.lt_add_of_pos_right (Nat.succ_pos k)).trans_le hs)
    have e : hop d f (z, (delay d).showAt n i) = (z, (delay d).showAt n (i + 1)) := by
      simp only [hop, ne, ↓reduceIte, hz, Dial.showAt_succ]
    rw [iterate_succ_apply, e]
    exact ih _ (Nat.succ_pos _) (by omega)

private theorem walk {r} (hr : f r = r) (x j) :
    (∃ h < (delay d).N n, (spin d f)^[h] (r, r) = (x, j)) ↔ LMT.Reaches f x r := by
  let := Fintype.ofEquiv _ (d.rank n).symm
  change (∃ h < d.N n * d.N n, _) ↔ _
  have e : Fintype.card (V n) = d.N n :=
    (Fintype.card_congr (d.rank n)).trans (Fintype.card_fin _)
  rw [spin_eq, ← e]
  exact LMT.walk hr (d.cycle n) x r j

/-- Starting with delay count zero and for `k` within the delay capacity:
if `j+1 ≤ k` backwards steps would land on `(r,r)` for some root `r`,
we'll find that root in `k` hops (pausing as necessary). -/
private theorem stop {r} (hr : f r = r) (k j : ℕ) (z : Pair V n)
    (hk : k ≤ (delay d).N n) (hj : j < k) (hz : (spin d f)^[j] (r, r) = z) :
    ((hop d f)^[k] (spin d f z, (delay d).zero n)).1.1 = r := by
  induction k generalizing j z with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ k ih =>
    have e : hop d f (spin d f z, (delay d).zero n) =
        (z, if f z.1 = z.1 then (delay d).showAt n 1 else (delay d).zero n) := by
      simp only [hop, ↓reduceIte, unspin_spin]
      rfl
    rw [iterate_succ_apply, e]
    split
    next fixed =>
      rw [pause d f z fixed 1 k (Nat.zero_lt_succ _) (by omega)]
      obtain ⟨h, hf⟩ := (walk d f hr z.1 z.2).mp ⟨j, hj.trans_le hk, hz⟩
      exact (iterate_fixed fixed h).symm.trans hf
    next not_fixed =>
      cases j with
      | zero => cases hz; exact (not_fixed hr).elim
      | succ j =>
        rw [← hz, iterate_succ_apply']
        exact ih j _ (Nat.le_of_succ_le hk) (Nat.lt_of_succ_lt_succ hj) rfl

-- Start one spin ahead of (x,x). Thus first thing we do is test x.
private def init (x : V n) : State V n := ((x, d.inc n x), (delay d).zero n)

private def finalState (x : V n) :=
  (hop d f)^[(delay d).N n] (init d x)

private theorem found {r x} (hr : f r = r) (hx : LMT.Reaches f x r) :
    (finalState d f x).1.1 = r := by
  obtain ⟨j, hj, h⟩ := (walk d f hr x x).mpr hx
  have hs : spin d f (x, x) = (x, d.inc n x) := by
    unfold spin cross; split <;> rfl
  rw [finalState, init, ← hs]
  exact stop d f hr _ j _ (Nat.le_refl _) hj h

end

/-! ### Executability -/

private abbrev pair (v : Track V) : Track (Pair V) := v.prod v
private abbrev state (v : Track V) : Track (State V) := (pair v).prod (pair v)

section

variable {α I X : Type} {w : α → ℕ} {u : Source w I X} {v : Track V}
  {d : Dial V} (hd : d.Regular v)
  {f : ∀ x, V (w x) → V (w x)}
  (hf : ∀ ⦃z⦄, u.Has v z → u.Has v (fun x => f x (z x)))

include hf

private theorem has_cross {z} (h : u.Has (pair v) z) :
    u.Has (pair v) (fun x => cross (f x) (z x)) := by
  classical
  have he : u.Scalar (fun x => decide (LMT.Adj (f x) (z x).1 (z x).2)) := by
    refine (((hf h.fst).eq h.snd).map₂ ((hf h.snd).eq h.fst) Bool.or).congr (fun x => ?_)
    exact Bool.eq_iff_iff.mpr (by simp [LMT.Adj])
  exact Has.ite he (h.snd.pair h.fst) h

include hd

private theorem has_spin {z} (h : u.Has (pair v) z) :
    u.Has (pair v) (fun x => spin d (f x) (z x)) :=
  let hc := has_cross hf h
  hc.fst.pair (hd.inc hc.snd)

private theorem has_unspin {z} (h : u.Has (pair v) z) :
    u.Has (pair v) (fun x => unspin d (f x) (z x)) :=
  has_cross hf (h.fst.pair (hd.dec h.snd))

private theorem has_hop {z} (h : u.Has (state v) z) :
    u.Has (state v) (fun x => hop d (f x) (z x)) := by
  classical
  have c : (delay d).Regular (pair v) := hd.prod hd
  have h' := Has.ite (h.snd.eq (c.zero u)) (has_unspin hd hf h.fst) h.fst
  exact h'.pair (Has.ite ((hf h'.fst).eq h'.fst) (c.inc h.snd) h.snd)

private theorem has_unhop {z} (h : u.Has (state v) z) :
    u.Has (state v) (fun x => unhop d (f x) (z x)) := by
  classical
  have c : (delay d).Regular (pair v) := hd.prod hd
  have h' := Has.ite ((hf h.fst.fst).eq h.fst.fst) (c.dec h.snd) h.snd
  exact (Has.ite (h'.eq (c.zero u)) (has_spin hd hf h.fst) h.fst).pair h'

end

/-! ### Realization -/

/-- Time for one computation with retracing. -/
@[expose] def duration (size : ℕ → ℕ) (n : ℕ) :=
  let i := span n + ((span n + 1 + span n) * (size n * size n)) + span n
  ((span n + i) + span n) + (span n + i)

variable {α : Type} {w : α → ℕ}

private theorem run_silent
    {t : Track F} {v : Track V} {d : Dial V}
    (hd : d.Regular v)
    {step back : ∀ n, F n → F n}
    (hf : t.Map t step) (hb : t.Map t back)
    (inv : ∀ n, LeftInverse (back n) (step n))
    (hw : ∀ x, 0 < w x) (z z' : ∀ x, F (w x))
    (he : ∀ x, (step _)^[d.N (w x)] (z x) = z' x) :
    (t.box hw z).Can (t.box hw z') d.time := by
  rw [← funext he]
  exact Dial.iterate hd hf hb inv (tick := fun _ _ => false)
    (by intro _ _ _ _ _ _ _; exact (Scalar.const false).has) hw z (fun _ _ => 0)
    (fun _ => rfl) (fun _ _ _ => rfl)

section

variable {v : Track V} {d : Dial V}
  (hd : d.Regular v)
  {t : Track F}
  {step : ∀ n, F n → V n → V n} {start : ∀ n, F n → V n}
  (hf : (t.prod v).Map v (fun _ z => step _ z.1 z.2))
  (hs : t.Map v start)

include hd hf hs

private theorem up (hw : ∀ x, 0 < w x) (p : ∀ x, F (w x)) :
    (t.box hw p).Can
      ((t.prod (state v)).box hw
        (fun x => (p x, finalState d (step _ (p x)) (start _ (p x)))))
      (fun n => span n + (delay d).time n) := by
  let a := t.prod (state v)
  let q := fun x => (p x, init d (start _ (p x)))
  have dd : (delay d).Regular (pair v) := hd.prod hd
  have prep : (t.box hw p).Can (a.box hw q) span := by
    have h := t.has_box hw p
    have b := hs h
    exact box_regular (h.pair ((b.pair (hd.inc b)).pair (dd.zero _)))
      (a.has_box hw q).fst
  let go := fun n (z : F n × State V n) => (z.1, hop d (step _ z.1) z.2)
  let undo := fun n (z : F n × State V n) => (z.1, unhop d (step _ z.1) z.2)
  have hg : a.Map a go := by
    intro β I X w' u z h
    exact h.fst.pair (has_hop hd (f := fun x => step _ (z x).1)
      (fun _ hz => hf (h.fst.pair hz)) h.snd)
  have hu : a.Map a undo := by
    intro β I X w' u z h
    exact h.fst.pair (has_unhop hd (f := fun x => step _ (z x).1)
      (fun _ hz => hf (h.fst.pair hz)) h.snd)
  have hi (n) : LeftInverse (undo n) (go n) :=
    fun z => Prod.ext rfl (unhop_hop ..)
  have it (n k) (y : F n) (s) :
      (go n)^[k] (y, s) = (y, (hop d (step _ y))^[k] s) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih]
  exact prep.seq (run_silent dd hg hu hi hw q
    (fun x => (p x, finalState d (step _ (p x)) (start _ (p x))))
    (fun _ => it ..))

end

/-- Evaluate a deterministic algorithm by reversible tours.

The configuration graph can depend on the input `p`. Give regular one-step
transition, start vertex, and readout of a result from a terminal vertex.
Terminals are just fixed points. For each instance give an ordinary halting
computation; all we require is reachability, not a time bound. One can
impose promises on this family; the one-step transition itself must be
regular even on junk.

The input with the result adjoined can then be produced reversibly. -/
theorem can_compute
    {v : Track V} (hv : v.Dialable)
    {t : Track F} {ans : Track G}
    {step : ∀ n, F n → V n → V n} {start : ∀ n, F n → V n}
    {out : ∀ n, V n → G n}
    (hf : (t.prod v).Map v (fun _ z => step _ z.1 z.2))
    (hs : t.Map v start)
    (hr : v.Map ans out)
    (hw : ∀ x, 0 < w x) (p : ∀ x, F (w x)) (r : ∀ x, G (w x))
    (halt : ∀ x, ∃ z,
      step _ (p x) z = z ∧ LMT.Reaches (step _ (p x)) (start _ (p x)) z ∧ out _ z = r x) :
    (t.box hw p).Can
      ((t.prod ans).box hw (fun x => (p x, r x)))
      (duration (fun n => Nat.card (V n))) := by
  obtain ⟨d, hd⟩ := hv
  rw [funext d.card]
  let last := fun x => finalState d (step _ (p x)) (start _ (p x))
  have read (x) : out _ (last x).1.1 = r x := by
    obtain ⟨z, hz, h, h'⟩ := halt x
    exact (congrArg (out _) (found d _ hz h)).trans h'
  have a := up hd (step := step) hf hs hw p
  let pr := fun x => (p x, r x)
  have b := up hd (t := t.prod ans)
    (step := fun _ z => step _ z.1)
    (start := fun _ z => start _ z.1)
    (by intro _ _ _ _ _ _ h; exact hf (h.fst.fst.pair h.snd))
    (by intro _ _ _ _ _ _ h; exact hs h.fst) hw pr
  let plain := t.prod (state v)
  let wide := (t.prod ans).prod (state v)
  have m :
      (plain.box hw (fun x => (p x, last x))).Can
        (wide.box hw (fun x => (pr x, last x))) span := by
    have h := plain.has_box hw (fun x => (p x, last x))
    have k := wide.has_box hw (fun x => (pr x, last x))
    exact box_regular
      ((h.fst.pair ((hr h.snd.fst.fst).congr read)).pair h.snd)
      (k.fst.fst.pair k.snd)
  exact (a.seq m).seq b.reverse

/-- Dummy run with exactly the same duration. -/
theorem can_wait {v : Track V} (hv : v.Dialable)
    (t : Track F) (hw : ∀ x, 0 < w x) (p : ∀ x, F (w x)) :
    (t.box hw p).Can (t.box hw p) (duration (fun n => Nat.card (V n))) := by
  obtain ⟨d, hd⟩ := hv
  rw [funext d.card]
  have a := can_skip (t.box hw p)
  have h : t.Map t (fun _ => id) := by intro _ _ _ _ _ _ h; exact h
  have b := a.seq (run_silent (hd.prod hd) h h (fun _ _ => rfl) hw p p (fun _ => by simp))
  exact (b.seq a).seq b

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Tour

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Decode

open NC Source Rev Rev.LMT

abbrev Pair (w : ℕ) := BitVec w × BitVec w

/-- Oracle access by a projection (to a word and index). -/
@[expose] def Access {w} (proj : BitVec w → Pair w) (o : ℕ) : Prop :=
  ∀ i, (proj i).1.getLsbD (proj i).2.toNat = o.testBit i.toNat

structure Env (w : ℕ) where
  n : ℕ
  prog : ℕ
  width : ℕ
  proj : BitVec w → Pair w

variable (M : Machine) {ι : Type}

/-- Specification for decoding. Address segment for word `j` starts
at `slot j * w`. -/
@[expose] def Correct (slot : ι → ℕ) {w} (e : Env w) (y : ι → BitVec w) : Prop :=
  e.width = w ∧
    ∃ o, Access e.proj o ∧
      ∀ j i, i < w → M.Halts o.testBit w Set.univ
        (M.init e.n (slot j * w + i) e.prog) ((y j).getLsbD i)

structure Reg {α I X : Type} {w : α → ℕ}
    (u : Source w I X) (e : ∀ x, Env (w x)) : Prop where
  n : u.Has .bits (fun x => BitVec.ofNat _ (e x).n)
  prog : u.Has .bits (fun x => BitVec.ofNat _ (e x).prog)
  width : u.Has .bits (fun x => BitVec.ofNat _ (e x).width)
  proj : ∀ ⦃a⦄, u.Has .bits a → u.Has (.prod .bits .bits) (fun x => (e x).proj (a x))

/-! ### Algorithm, one word -/

private abbrev Regs (w : ℕ) := M.Reg → BitVec w

private abbrev V (w : ℕ) := Pair w × Option M.PC × Regs M w × Pair w

private abbrev pair : Track Pair := Track.bits.prod Track.bits
private abbrev regs : Track (Regs M) := Track.bits.arr _
private abbrev v : Track (V M) :=
  pair.prod ((Track.rep _).prod ((regs M).prod pair))

section

variable {w : ℕ}

private def ask : Instr M.Reg M.PC → M.Reg
  | .ask r _ => r
  | _ => M.input 0

-- `p` : bit counter (number of bits remaining or index being computed),
-- accumulated high bits.
private def ret (p : Pair w) : V M w :=
  (p, none, fun _ => 0, (0, 0))

private def probe (p : Pair w) (c : M.PC) (r : Regs M w) (q : Pair w) : V M w :=
  (p, some c, r, q)

private def clip (w) (r : M.Reg → ℕ) : Regs M w :=
  fun i => BitVec.ofNat w (r i)

private def collect (p : Pair w) (b : Bool) :=
  ret M (p.1, BitVec.ofNat w (2 * p.2.toNat + b.toNat))

variable (e : Env w)

private def run (p : Pair w) (z : M.Config) :=
  let r := clip M w z.2
  probe M p z.1 r (e.proj (r (ask M (M.instr z.1))))

-- Continuing with a machine step after finishing the probe
private def go (p : Pair w) (r : Regs M w) (bit : Bool) (s : Instr M.Reg M.PC) : V M w :=
  (s.step (fun _ => bit) (fun i => (r i).toNat)).elim (collect M p) (run M e p)

private def start := ret M (BitVec.ofNat _ e.width, 0#w)

variable (j : ℕ)

private def init (p : Pair w) :=
  run M e p (M.init e.n (j * e.width + p.1.toNat) e.prog)

private def stepAt (p : Pair w) (r : Regs M w) (q : Pair w) : Option M.PC → V M w
  | none => if p.1 = 0 then ret M p else init M e j (p.1 - 1, p.2)
  | some c => if q.2 = 0 then go M e p r (q.1.getLsbD 0) (M.instr c)
      else probe M p c r (q.1 >>> (1 : ℕ), q.2 - 1)

private def step (z : V M w) := stepAt M e j z.1 z.2.2.1 z.2.2.2 z.2.1

/-! #### Correctness -/

theorem toNat_clip {i} (h : i < 2 ^ w) : (BitVec.ofNat w i).toNat = i :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)

theorem clip_id (z : BitVec w) : BitVec.ofNat w z.toNat = z := by simp

private theorem nz {i} (h : i + 1 < 2 ^ w) : BitVec.ofNat w (i + 1) ≠ 0 :=
  fun hz => False.elim (Nat.succ_ne_zero i
    ((toNat_clip h).symm.trans (congrArg BitVec.toNat hz)))

private theorem pred (i) : BitVec.ofNat w (i + 1) - 1 = BitVec.ofNat w i := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel ..

private theorem probe_bits (p c r) (i : ℕ) (hi : i < 2 ^ w) (a : BitVec w) :
    Reaches (step M e j) (probe M p c r (a, BitVec.ofNat w i))
      (go M e p r (a.getLsbD i) (M.instr c)) := by
  induction i generalizing a with
  | zero =>
    refine Reaches.one.trans ?_
    rw [step, probe, stepAt, ite_eq_left (by rfl)]
  | succ i ih =>
    refine Reaches.one.trans ?_
    rw [step, probe, stepAt, ite_eq_right (nz hi), pred]
    have h := ih (Nat.lt_of_succ_lt hi) (a >>> (1 : ℕ))
    rw [BitVec.getLsbD_ushiftRight, Nat.add_comm] at h
    exact h

private theorem instr_eq (O) (v) (s : Instr M.Reg M.PC) :
    s.step (fun _ => O (v (ask M s))) v = s.step O v := by
  cases s <;> rfl

private theorem run_step {o} (he : Access e.proj o) (p) (z : M.Config)
    (hz : M.OK w Set.univ z) :
    Reaches (step M e j) (run M e p z)
      ((M.step o.testBit z).elim (collect M p) (run M e p)) := by
  let r := clip M w z.2
  let addr := ask M (M.instr z.1)
  have hr (i) : (r i).toNat = z.2 i :=
    toNat_clip (Nat.size_le.mp ((Machine.reg_size_le _ _).trans hz.1))
  have h := probe_bits M e j p z.1 r _ (e.proj (r addr)).2.isLt (e.proj (r addr)).1
  rw [clip_id, he, hr, go, funext hr, instr_eq] at h
  exact h

private theorem run_halts {o} (he : Access e.proj o) (p) {z b}
    (h : M.Halts o.testBit w Set.univ z b) :
    Reaches (step M e j) (run M e p z) (collect M p b) := by
  induction h with
  | done hok hs =>
    have h := run_step M e j he p _ hok
    rw [hs] at h
    exact h
  | next hok hs _ ih =>
    have h := run_step M e j he p _ hok
    rw [hs] at h
    exact h.trans ih

private theorem unpack (x : ℕ) :
    2 * (x >>> 1) + (x.testBit 0).toNat = x := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.testBit_zero]
  by_cases h : x % 2 = 1
  · rw [decide_eq_true h, Bool.toNat_true]; omega
  · rw [decide_eq_false h, Bool.toNat_false]; omega

private theorem push (y : BitVec w) (i : ℕ) :
    BitVec.ofNat w (2 * (y >>> (i + 1)).toNat + (y.getLsbD i).toNat) = y >>> i := by
  have h := unpack (y.toNat >>> i)
  rw [Nat.testBit_shiftRight, Nat.add_zero, BitVec.testBit_toNat, ← Nat.shiftRight_add] at h
  rw [BitVec.toNat_ushiftRight, h, ← BitVec.toNat_ushiftRight, clip_id]

private theorem halts {o} (he : Access e.proj o) (hw : e.width = w)
    (y : BitVec w)
    (h : ∀ i, i < w → M.Halts o.testBit w Set.univ
      (M.init e.n (j * w + i) e.prog) (y.getLsbD i)) :
    Reaches (step M e j) (start M e) (ret M (0, y)) := by
  suffices ∀ i : ℕ, i ≤ w → Reaches (step M e j)
      (ret M (BitVec.ofNat w i, y >>> i)) (ret M (0, y)) by
    rw [start, hw]
    simpa only [BitVec.ushiftRight_eq_zero (Nat.le_refl w)] using this w le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [BitVec.ushiftRight_zero]
    exact .refl _
  | succ i ih =>
    intro hi
    have hn := hi.trans_lt Nat.lt_two_pow_self
    refine Reaches.one.trans ?_
    rw [step, ret, stepAt, ite_eq_right (nz hn), pred, init, hw,
      toNat_clip (Nat.lt_of_succ_lt hn)]
    refine (run_halts M e j he _ (h i hi)).trans ?_
    rw [collect, push]
    exact ih (Nat.le_of_succ_le hi)

private theorem stopped (y : BitVec w) : step M e j (ret M (0, y)) = ret M (0, y) := by
  rw [step, ret, stepAt, ite_eq_left (by rfl)]
  rfl

end

/-! #### Regularity -/

section

variable {α I X : Type} {w : α → ℕ} {u : Source w I X}
variable {p q : ∀ x, Pair (w x)} {r : ∀ x, M.Reg → BitVec (w x)}

private abbrev HasN (u : Source w I X) (f : α → ℕ) :=
  u.Has .bits (fun x => BitVec.ofNat _ (f x))

private theorem HasN.of {a} (h : u.Has .bits a) : HasN u (fun x => (a x).toNat) :=
  h.congr (fun _ => (clip_id _).symm)

private theorem HasN.half {a} (h : u.Has .bits a) : HasN u (fun x => (a x).toNat / 2) :=
  (of h.shr).congr (fun x => by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one])

private theorem HasN.plus {f g} (h : HasN u f) (k : HasN u g) :
    HasN u (fun x => f x + g x) :=
  (h.add k).congr (fun _ => (BitVec.ofNat_add ..).symm)

private theorem HasN.times {f} (h : HasN u f) (n : ℕ) : HasN u (fun x => n * f x) := by
  induction n with
  | zero => simp only [Nat.zero_mul]; exact .zero
  | succ n ih =>
    simp only [Nat.succ_mul]
    exact ih.plus h

private theorem push_regular {a} (h : u.Has .bits a) (b : Bool) :
    HasN u (fun x => 2 * (a x).toNat + b.toNat) :=
  ((HasN.of h).times 2).plus (.ofNat _)

private theorem ret_regular (hp : u.Has pair p) :
    u.Has (v M) (fun x => ret M (p x)) :=
  hp.pair <| (Scalar.const none).has.pair <|
    Has.pair (Has.pi (fun _ => .zero)) (Has.pair .zero .zero)

private theorem probe_regular {c : α → M.PC} (hp : u.Has pair p) (hc : u.Scalar c)
    (hr : u.Has (regs M) r) (hq : u.Has pair q) :
    u.Has (v M) (fun x => probe M (p x) (c x) (r x) (q x)) :=
  hp.pair ((hc.map some).has.pair (hr.pair hq))

open Classical in
private theorem update_regular (hr : u.Has (regs M) r)
    (i : M.Reg) {f} (h : HasN u f) (k) :
    HasN u (fun x => (Function.update ((fun t => (r x t).toNat) : M.Reg → ℕ) i (f x)) k) := by
  by_cases he : k = i
  · simp only [he, Function.update_self]
    exact h
  · simp only [Function.update_of_ne he]
    exact HasN.of (hr.get k)

variable {e : ∀ x, Env (w x)} (he : Reg u e)
include he

private theorem start_regular :
    u.Has (v M) (fun x => start M (e x)) :=
  ret_regular M (he.width.pair .zero)

private theorem run_regular (hp : u.Has pair p) {c} (hc : u.Scalar c)
    {s : α → M.Reg → ℕ} (hs : ∀ i, HasN u (fun x => s x i)) :
    u.Has (v M) (fun x => run M (e x) (p x) (c x, s x)) := by
  have hr : u.Has (regs M) (fun x => clip M _ (s x)) := Has.pi hs
  exact probe_regular M hp hc hr (he.proj <|
    Has.switch (hc.map (fun t => ask M (M.instr t))) (y := fun x => clip M _ (s x)) hr.get)

private theorem go_regular (hp : u.Has pair p) (hr : u.Has (regs M) r)
    {b} (hb : u.Scalar b) (s : Instr M.Reg M.PC) :
    u.Has (v M) (fun x => go M (e x) (p x) (r x) (b x) s) := by
  have h (i) := HasN.of (hr.get i)
  unfold go
  cases s with
  | halt t => exact ret_regular M (hp.fst.pair (push_regular hp.snd t))
  | ask i k => exact run_regular M he hp (hb.map k) h
  | push i t c =>
    exact run_regular M he hp (.const c)
      (update_regular M hr i (push_regular (hr.get i) t))
  | copy i j c => exact run_regular M he hp (.const c) (update_regular M hr i (h j))
  | clear i c =>
    have hx : HasN u (fun _ => 0) := .zero
    exact run_regular M he hp (.const c) (update_regular M hr i hx)
  | pop i k =>
    have hc : u.Scalar (fun x => k ((r x i).toNat.testBit 0)) :=
      ((hr.get i).low.map k).congr (fun _ => congrArg k (BitVec.testBit_toNat _).symm)
    exact run_regular M he hp hc (update_regular M hr i (HasN.half (hr.get i)))
  | zero i c d =>
    have hc : u.Scalar (fun x => if (r x i).toNat = 0 then c else d) := by
      refine (((hr.get i).eq .zero).map (fun t => bif t then c else d)).congr (fun x => ?_)
      simp [BitVec.toNat_eq]
    exact run_regular M he hp hc h

private theorem init_regular (hp : u.Has pair p) (j : ℕ) :
    u.Has (v M) (fun x => init M (e x) j (p x)) := by
  unfold init Machine.init
  refine run_regular M he hp (.const _) (fun i => ?_)
  split
  · exact he.n
  split
  · exact (HasN.times he.width j).plus (HasN.of hp.fst)
  split
  · exact he.prog
  · exact .zero

private theorem step_regular (j : ℕ) {z} (hz : u.Has (v M) z) :
    u.Has (v M) (fun x => step M (e x) j (z x)) := by
  have hp := hz.fst
  have hr := hz.snd.snd.fst
  have hq := hz.snd.snd.snd
  refine Has.switch hz.snd.fst.scalar (y := fun x =>
    stepAt M (e x) j (z x).1 (z x).2.2.1 (z x).2.2.2) ?_
  rintro (_ | c)
  · exact Has.ite (hp.fst.eq .zero) (ret_regular M hp)
      (init_regular M he ((hp.fst.sub .one).pair hp.snd) j)
  · exact Has.ite (hq.snd.eq .zero)
      (go_regular M he hp hr hq.fst.low (M.instr c))
      (probe_regular M hp (.const c) hr (hq.fst.shr.pair (hq.snd.sub .one)))

end

/-! ### Parallel words -/

open Function Filter

variable [Finite ι]

private theorem parallel {A : Type} (f : ι → A → A) (x y : ι → A)
    (h : ∀ i, Reaches (f i) (x i) (y i)) (k : ∀ i, f i (y i) = y i) :
    Reaches (fun z i => f i (z i)) x y := by
  let g := fun (z : ι → A) i => f i (z i)
  have it (n) (i) : g^[n] x i = (f i)^[n] (x i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact congrArg _ ih
  have e : ∀ᶠ n in atTop, ∀ i, g^[n] x i = y i := by
    rw [eventually_all]
    intro i
    obtain ⟨m, hm⟩ := h i
    refine (eventually_ge_atTop m).mono (fun n hn => ?_)
    rw [it, ← Nat.sub_add_cancel hn, iterate_add_apply, hm]
    exact iterate_fixed (k i) _
  obtain ⟨n, hn⟩ := e.exists
  exact ⟨n, funext hn⟩

variable (ι)

private theorem dialable : ((v M).arr ι).Dialable :=
  let p := Track.dialable_bits.prod Track.dialable_bits
  (p.prod ((Track.dialable_rep _).prod ((Track.dialable_bits.arr _).prod p))).arr _

@[expose] def time : ℕ → ℕ :=
  Tour.duration (fun w =>
    let n := 2 ^ w
    let p := n * n
    (p * (Nat.card (Option M.PC) * (n ^ Nat.card M.Reg * p))) ^ Nat.card ι)

private theorem time_eq :
    time M ι = Tour.duration (fun w => Nat.card (ι → V M w)) := by
  unfold time
  refine congrArg Tour.duration (funext fun w => ?_)
  have e : Nat.card (BitVec w) = 2 ^ w := Dial.bits.card _
  simp only [V, Pair, Regs, Nat.card_prod, Nat.card_fun, e]

variable {F : ℕ → Type} (t : Track F) {α : Type} {w : α → ℕ}

/-- Dummy delay (matching decoding exactly). -/
theorem can_delay (hw : ∀ x, 0 < w x) (p : ∀ x, F (w x)) :
    (t.box hw p).Can (t.box hw p) (time M ι) := by
  rw [time_eq]
  exact Tour.can_wait (dialable M ι) t hw p

variable {ι}

/-- Decode the packet on any family with correct machine outputs.
`henv` requires the dependence of the environment on the input tracks,
including the address projection, to be regular. -/
theorem can_decode (env : ∀ n, F n → Env n)
    (henv : ∀ {β I X : Type} {n : β → ℕ} {u : Source n I X} {q},
      u.Has t q → Reg u (fun x => env _ (q x)))
    (slot : ι → ℕ)
    (hw : ∀ x, 0 < w x) (p : ∀ x, F (w x)) (y : ∀ x, ι → BitVec (w x))
    (h : ∀ x, Correct M slot (env _ (p x)) (y x)) :
    (t.box hw p).Can
      ((t.prod (Track.bits.arr ι)).box hw (fun x => (p x, y x))) (time M ι) := by
  rw [time_eq]
  refine Tour.can_compute (dialable M ι)
    (step := fun n a z i => step M (env n a) (slot i) (z i))
    (start := fun n a _ => start M (env n a))
    (out := fun _ z i => (z i).1.2)
    ?_ ?_ ?_ hw p y ?_
  · intro _ _ _ _ _ _ hz
    exact Has.pi (fun i => step_regular M (henv hz.fst) _ (hz.snd.get i))
  · intro _ _ _ _ _ _ ha
    exact Has.pi (fun _ => start_regular M (henv ha))
  · intro _ _ _ _ _ _ hz
    exact Has.pi (fun i => (hz.get i).fst.snd)
  · intro x
    obtain ⟨hwidth, o, ho, hm⟩ := h x
    have he (i) := stopped M (env _ (p x)) (slot i) (y x i)
    exact ⟨_, funext he, parallel _ _ _ (fun i => halts M _ _ ho hwidth _ (hm i)) he, rfl⟩

/-! ### Oracle projections for tuples -/

section

variable {k : ℕ}

abbrev Proj (k) := BitVec k → Pair k

def leaf (z : BitVec k) : Proj k := fun a => (z, a)

def fork (s t : Proj k) : Proj k := fun a =>
  bif a.getLsbD 0 then t (a >>> (1 : ℕ)) else s (a >>> (1 : ℕ))

theorem Access.leaf (z : BitVec k) : Access (leaf z) z.toNat :=
  fun _ => (BitVec.testBit_toNat z).symm

theorem Access.fork {s t : Proj k} {m n} (h : Access s m) (g : Access t n) :
    Access (fork s t) (weave m n) := by
  intro a
  have e : (a >>> (1 : ℕ)).toNat = a.toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [Decode.fork, testBit_weave, ← BitVec.testBit_toNat a, Nat.testBit_zero]
  split
  next ha =>
    rw [decide_eq_false (by omega), Bool.cond_false, h, e]
  next ha =>
    rw [decide_eq_true (by omega), Bool.cond_true, g, e]

variable {I X : Type} {u : Source w I X}

@[expose] def RegProj (u : Source w I X) (s : ∀ x, Proj (w x)) : Prop :=
  ∀ ⦃a⦄, u.Has .bits a → u.Has (.prod .bits .bits) (fun x => s x (a x))

theorem RegProj.leaf {z} (h : u.Has .bits z) : RegProj u (fun x => leaf (z x)) :=
  fun _ ha => h.pair ha

theorem RegProj.fork {s t} (h : RegProj u s) (g : RegProj u t) :
    RegProj u (fun x => fork (s x) (t x)) :=
  fun _ ha => Has.cond ha.low (g ha.shr) (h ha.shr)

end

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Decode

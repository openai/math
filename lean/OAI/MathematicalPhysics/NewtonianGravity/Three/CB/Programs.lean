module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Graph
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Regular
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Equiv.Fin.Basic

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB

open Filter Function Dig

/-! ## Realizability -/

/-- Available colors for data cells. -/
abbrev Ink (k : ℕ) := Fin (k + 1)

variable {α X : Type}

/-- Arbitrary injection if possible. -/
def ink (k : ℕ) : X → Ink k := by
  classical
  exact if h : Nonempty (X ↪ Ink k) then ⇑h.some else (fun _ => 0)

theorem eventually_ink_injective [Finite X] :
    ∀ᶠ k in atTop, Injective (ink (X := X) k) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  filter_upwards [eventually_ge_atTop n] with k hk
  have h : Nonempty (X ↪ Ink k) :=
    ⟨e.toEmbedding.trans (Fin.castLEEmb (Nat.le_succ_of_le hk))⟩
  rw [ink, dite_eq_left h]
  exact h.some.injective

namespace Source

variable {w : α → ℕ} {I J O Y Z : Type}

@[expose] def packed (u : Source w I X) (k : ℕ) (x : α) : Tape (Cell (Ink k)) :=
  (word (ink k ∘ u.cells x), [])

/-- Realizability in time `t` (function of width) with tick count `c`
(function of instance). -/
@[expose] def Can (u : Source w I X) (v : Source w O Y) (t : ℕ → ℕ)
    (c : α → ℕ := fun _ => 0) : Prop :=
  ∀ᶠ k in atTop, ∃ g : Program (Cell (Ink k)) I O, ∀ x,
    Pass g (u.tag x) (u.packed k x) (v.tag x) (v.packed k x) (t (w x)) (c x)

variable {u : Source w I X} {v : Source w O Y} {t t' : ℕ → ℕ} {c c' : α → ℕ}

theorem Can.seq [Finite J] {m : Source w J Z} (h : u.Can m t c) (h' : m.Can v t' c') :
    u.Can v (fun n => t n + t' n) (fun x => c x + c' x) := by
  filter_upwards [h, h'] with k hk hk'
  obtain ⟨g, h⟩ := hk
  obtain ⟨g', h'⟩ := hk'
  exact ⟨g.seq g', fun x => (h x).seq (h' x)⟩

theorem Can.reverse (h : u.Can v t c) : v.Can u t c := by
  filter_upwards [h] with k hk
  obtain ⟨g, h⟩ := hk
  exact ⟨Dig.reverse g, fun x => (h x).reverse⟩

theorem Can.congr (h : u.Can v t c)
    (ht : ∀ x, t (w x) = t' (w x)) (hc : ∀ x, c x = c' x) :
    u.Can v t' c' := by
  filter_upwards [h] with k hk
  obtain ⟨g, h⟩ := hk
  exact ⟨g, fun x => by rw [← ht, ← hc]; exact h x⟩

theorem can_emit [Finite I] (b : I → Bool) :
    u.Can u (fun _ => 1) (fun x => (b (u.tag x)).toNat) :=
  Eventually.of_forall (fun _ => ⟨emit b, fun _ => pass_emit ..⟩)

/-! ## Reversible evaluation of regular functions

Suppose a bimachine computes, in addition to input `u`, an extra tag and
extra cell values. Let `v` be this extended data format.

First we connect `u` to a *peak* consisting of `v` together with the scan traces:

* Sweep forward, running the left machine, saving at each letter the
  incoming left state alongside the input letter.
* At the turnaround the final left state gives the extra tag.
* Sweep backward running the right machine; we can now produce the extra
  cell values. We also save the right state trace. At end the tag includes
  both final states.

The second connection is from `v` to that same peak: the very same procedure
on extended input, just passing through rather than computing the extra data.
Reversing this second connection gives the uncomputation for a `u` to `v`
program. Finally, two such programs pivoting on the joint data, one reversed,
give a reversible regular update.
-/

private def peak (v : Source w O Y)
    {L R : Type} (left : (x : α) → Fin (w x + 1) → L) (right : (x : α) → Fin (w x + 1) → R) :
    Source w ((O × L) × R) ((Y × L) × R) where
  tag x := ((v.tag x, left x (.last _)), right x 0)
  cells x i := ((v.cells x i, left x i.castSucc), right x i.succ)
  pos := v.pos

private def writeEmb {k : ℕ} {S : Type} (h : Injective (ink (X := X) k)) :
    S × X ↪ S × Ink k :=
  (Embedding.refl _).prodMap ⟨ink k, h⟩

section

variable [Finite I] [Finite O] [Finite X] [Finite Y]

/-- Ascend from input to peak, where the extended tag is computed by `out`
and extended cell by `mark`. The extensions retain original values via
projections `old` and `read`. -/
private theorem ascend (l : u.Scan false) (r : u.Scan true)
    (out : I → l.S → O) (mark : I → X → l.S → r.S → Y)
    (old : O → I) (read : Y → X)
    (ho : ∀ i a, old (out i a) = i)
    (hr : ∀ i z a b, read (mark i z a b) = z)
    (ot : ∀ x, out (u.tag x) (l.atCut x (.last _)) = v.tag x)
    (mc : ∀ x i,
      mark (u.tag x) (u.cells x i) (l.atCut x i.castSucc) (r.atCut x i.succ) = v.cells x i) :
    u.Can (peak v l.atCut r.atCut) (fun n => len n + len n) := by
  filter_upwards [eventually_ink_injective (X := X), eventually_ink_injective (X := X × l.S),
    eventually_ink_injective (X := (Y × l.S) × r.S)] with k hk hm hp
  -- Forward sweep
  let start : I ↪ I × l.S :=
    ⟨fun i => (i, l.init i), fun _ _ h => (Prod.mk.inj h).1⟩
  let fw : (I × l.S) × X ↪ (I × l.S) × (X × l.S) :=
    ⟨fun ((i, a), z) => ((i, l.step i z a), (z, a)), by
      apply LeftInverse.injective (g := fun ((i, _), (z, a)) => ((i, a), z))
      intro; rfl⟩
  let g := Sweep.program (writeEmb hk) (fw.trans (writeEmb hm)) false false
  -- Backward sweep
  let turn : I × l.S ↪ (O × l.S) × r.S :=
    ⟨fun (i, a) => ((out i a, a), r.init i), by
      apply LeftInverse.injective (g := fun ((j, a), _) => (old j, a))
      rintro ⟨i, a⟩
      exact Prod.ext (ho i a) rfl⟩
  let bw : ((O × l.S) × r.S) × (X × l.S) ↪
      ((O × l.S) × r.S) × ((Y × l.S) × r.S) :=
    ⟨fun ((p, b), (z, a)) => ((p, r.step (old p.1) z b), ((mark (old p.1) z a b, a), b)), by
      apply LeftInverse.injective (g := fun ((p, _), ((y, a), b)) => ((p, b), (read y, a)))
      rintro ⟨⟨p, b⟩, z, a⟩
      exact Prod.ext rfl (Prod.ext (hr _ z a b) rfl)⟩
  let g' := Sweep.program (writeEmb hm) (bw.trans (writeEmb hp)) true false
  refine ⟨(g.trim start (.refl _)).seq (g'.trim turn (.refl _)), fun x => ?_⟩
  let a := l.atCut x (.last _)
  let mid := fun i => ink k (u.cells x i, l.atCut x i.castSucc)
  have cost : Sweep.cost false * len (w x) = len (w x) := Nat.one_mul _
  rw [← cost]
  refine Pass.seq (m := (u.tag x, a)) (q := ([], (word mid).reverse)) (k := 0) (k' := 0)
    (pass_trim _ _ ?_) (pass_trim _ _ ?_)
  · rw [show start (u.tag x) = (u.tag x, l.atCut x 0) from
        Prod.ext rfl (l.left_start x).symm]
    refine Sweep.forward _ _ _ (ink k ∘ u.cells x) mid
      (fun j => (u.tag x, l.atCut x j)) (fun i => ?_)
    exact ⟨((u.tag x, l.atCut x i.castSucc), u.cells x i), rfl,
      Prod.ext (Prod.ext rfl (l.left_next x i).symm) rfl⟩
  · rw [show turn (u.tag x, a) = ((v.tag x, a), r.atCut x (.last _)) from
        Prod.ext (Prod.ext (ot x) rfl) (r.right_start x).symm]
    refine Sweep.backward _ _ _ mid (ink k ∘ (peak v l.atCut r.atCut).cells x)
      (fun j => ((v.tag x, a), r.atCut x j)) (fun i => ?_)
    refine ⟨(((v.tag x, a), r.atCut x i.succ), (u.cells x i, l.atCut x i.castSucc)), rfl, ?_⟩
    have e : old (v.tag x) = u.tag x := by rw [← ot, ho]
    change (((v.tag x, a), r.step (old (v.tag x)) (u.cells x i) (r.atCut x i.succ)),
      ink k ((mark (old (v.tag x)) (u.cells x i) (l.atCut x i.castSucc) (r.atCut x i.succ),
              l.atCut x i.castSucc), r.atCut x i.succ)) = _
    rw [e, mc, ← r.right_next]
    rfl

end

/-- Run the same scan on projected data. -/
private def Scan.adapt {b} (l : u.Scan b) (old : O → I) (read : Y → X)
    (ho : ∀ x, old (v.tag x) = u.tag x)
    (hr : ∀ x i, read (v.cells x i) = u.cells x i) : v.Scan b where
  S := l.S
  init j := l.init (old j)
  step j y := l.step (old j) (read y)
  atCut := l.atCut
  start x := by rw [ho]; exact l.start x
  next x i := by rw [ho, hr]; exact l.next x i

section

variable [Finite I] [Finite O] [Finite X] [Finite Y]

private theorem expand (l : u.Scan false) (r : u.Scan true)
    (out : I → l.S → O) (mark : I → X → l.S → r.S → Y)
    (old : O → I) (read : Y → X)
    (ho : ∀ i a, old (out i a) = i)
    (hr : ∀ i z a b, read (mark i z a b) = z)
    (ot : ∀ x, out (u.tag x) (l.atCut x (.last _)) = v.tag x)
    (mc : ∀ x i,
      mark (u.tag x) (u.cells x i) (l.atCut x i.castSucc) (r.atCut x i.succ) = v.cells x i) :
    u.Can v (fun n => 4 * len n) := by
  have h := ascend l r out mark old read ho hr ot mc
  have po (x) : old (v.tag x) = u.tag x := by rw [← ot, ho]
  have pr (x i) : read (v.cells x i) = u.cells x i := by rw [← mc, hr]
  have k : v.Can (peak v l.atCut r.atCut) (fun n => len n + len n) :=
    ascend (l.adapt old read po pr) (r.adapt old read po pr)
      (fun j _ => j) (fun _ y _ _ => y) id id
      (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  refine (h.seq k.reverse).congr (fun x => ?_) (fun _ => rfl)
  omega

end

/-- The time for one reversible regular update. -/
@[expose] def span (n : ℕ) := 8 * len n

/-- A regular operation from `u` to `v` with regular inverse can be realized
by reversible sweeps. It suffices to have both statements on the family:
e.g., a regular operation returning the input given the output, even if
not truly an inverse on all strings. -/
theorem can_regular [Finite I] [Finite O] [Finite X] [Finite Y]
    (ft : u.Scalar v.tag) (fc : u.Vec v.cells)
    (bt : v.Scalar u.tag) (bc : v.Vec u.cells) : u.Can v span := by
  let m : Source w (I × O) (X × Y) :=
    ⟨fun x => (u.tag x, v.tag x), fun x i => (u.cells x i, v.cells x i), u.pos⟩
  have h : u.Can m (fun n => 4 * len n) := by
    obtain ⟨s, f, hf⟩ := ft
    obtain ⟨l, r, g, hg⟩ := fc
    exact expand (s.prod l) r
      (fun i a => (i, f i a.1)) (fun i z a b => (z, g i z a.2 b))
      Prod.fst Prod.fst (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun x => Prod.ext rfl (hf x).symm) (fun x i => Prod.ext rfl (hg x i).symm)
  have k : v.Can m (fun n => 4 * len n) := by
    obtain ⟨s, f, hf⟩ := bt
    obtain ⟨l, r, g, hg⟩ := bc
    exact expand (s.prod l) r
      (fun j a => (f j a.1, j)) (fun j z a b => (g j z a.2 b, z))
      Prod.snd Prod.snd (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun x => Prod.ext (hf x).symm rfl) (fun x i => Prod.ext (hg x i).symm rfl)
  refine (h.seq k.reverse).congr (fun x => ?_) (fun _ => rfl)
  unfold span
  omega

theorem can_skip [Finite I] [Finite X] (u : Source w I X) :
    u.Can u span :=
  can_regular u.tag_scalar u.cells_vec u.tag_scalar u.cells_vec

end Source

/-!
## Regular dials

Counters with regular increment/decrement. We use full-cycle counters both
for iteration and for the configuration-graph tour. Here we show how to
build such a dial on finite-control times an array of words.
-/

@[expose] section
variable {F G : ℕ → Type}

namespace Track

/-- A regular operation on tracks. -/
def Map (t : Track F) (v : Track G) (f : ∀ n, F n → G n) : Prop :=
  ∀ ⦃α I X : Type⦄ ⦃w : α → ℕ⦄ ⦃u : Source w I X⦄ ⦃z⦄, u.Has t z →
    u.Has v (fun x => f _ (z x))

end Track

/-- Enumeration from zero. -/
structure Dial (F : ℕ → Type) where
  N : ℕ → ℕ
  pos (n : ℕ) : 0 < N n
  rank (n : ℕ) : F n ≃ Fin (N n)

namespace Dial

variable (d : Dial F) (n : ℕ)

theorem card : Nat.card (F n) = d.N n :=
  (Nat.card_congr (d.rank n)).trans (Nat.card_fin _)

instance : NeZero (d.N n) := ⟨(d.pos n).ne'⟩

def zero : F n := (d.rank n).symm 0

def inc : F n ≃ F n :=
  (d.rank n).trans ((Equiv.addRight 1).trans (d.rank n).symm)

theorem rank_zero : d.rank n (d.zero n) = 0 := (d.rank n).apply_symm_apply _

theorem rank_inc (a) : d.rank n (d.inc n a) = d.rank n a + 1 :=
  (d.rank n).apply_symm_apply _

open Fin.NatCast in
theorem rank_iter (a) (j : ℕ) :
    d.rank n ((d.inc n)^[j] a) = d.rank n a + j := by
  induction j with
  | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', rank_inc, ih, Nat.cast_succ, add_assoc]

theorem cycle (a b) : ∃ j : ℕ, (d.inc n)^[j] a = b := by
  refine ⟨(d.rank n b - d.rank n a).val, (d.rank n).injective ?_⟩
  rw [rank_iter]
  simp

/-- Value after `j` increments starting at zero. -/
def showAt (j : ℕ) := (d.inc n)^[j] (d.zero n)

theorem rank_showAt (j : ℕ) : (d.rank n (d.showAt n j)).val = j % d.N n := by
  rw [showAt, rank_iter, rank_zero, zero_add]
  rfl

theorem showAt_succ (j : ℕ) : d.showAt n (j + 1) = d.inc n (d.showAt n j) :=
  Function.iterate_succ_apply' ..

theorem showAt_N : d.showAt n (d.N n) = d.zero n := by
  apply (d.rank n).injective
  apply Fin.ext
  rw [rank_showAt, Nat.mod_self, rank_zero]
  rfl

theorem showAt_ne_zero {j} (hj : 0 < j) (hlt : j < d.N n) : d.showAt n j ≠ d.zero n := by
  intro e
  have h := d.rank_showAt n j
  rw [Nat.mod_eq_of_lt hlt, e, rank_zero] at h
  exact hj.ne h

/-- Increment, decrement and zero can be computed by finite automata. -/
structure Regular (t : Track F) : Prop where
  zero {α I X : Type} {w : α → ℕ} (u : Source w I X) :
    u.Has t (fun _ => d.zero _)
  inc : t.Map t (fun n => d.inc n)
  dec : t.Map t (fun n => (d.inc n).symm)

/-! ### Constants and words -/

def const {A : Type} {m : ℕ} (h : 0 < m) (e : A ≃ Fin m) :
    Dial (fun _ => A) :=
  ⟨fun _ => m, fun _ => h, fun _ => e⟩

theorem regular_const {A : Type} [Finite A] {m : ℕ} (h : 0 < m) (e : A ≃ Fin m) :
    (const h e).Regular (.rep A) := by
  let : Nonempty A := ⟨e.symm ⟨0, h⟩⟩
  exact {
    zero := fun _ => (Source.Scalar.const ((const h e).zero 0)).has
    inc := by
      intro α I X w u z hz
      exact (hz.scalar.map ((const h e).inc 0)).has
    dec := by
      intro α I X w u z hz
      exact (hz.scalar.map ((const h e).inc 0).symm).has
  }

def bits : Dial BitVec where
  N n := 2 ^ n
  pos n := Nat.two_pow_pos n
  rank _ := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩

private theorem bits_inc (z : BitVec n) : bits.inc n z = z + 1 := rfl

private theorem bits_dec (z : BitVec n) : (bits.inc n).symm z = z - 1 := by
  apply (bits.inc n).injective
  rw [Equiv.apply_symm_apply, bits_inc, BitVec.sub_add_cancel]

theorem bits_regular : bits.Regular .bits where
  zero _ := Source.Has.zero
  inc := by
    intro α I X w u z hz
    exact (hz.add .one).congr (fun _ => (bits_inc ..).symm)
  dec := by
    intro α I X w u z hz
    exact (hz.sub .one).congr (fun _ => (bits_dec ..).symm)

/-! ### Products -/

def prod (g : Dial G) : Dial (fun n => F n × G n) where
  N k := d.N k * g.N k
  pos k := Nat.mul_pos (d.pos k) (g.pos k)
  rank k := ((d.rank k).prodCongr (g.rank k)).trans finProdFinEquiv

private theorem val_inc_fin {m : ℕ} [NeZero m] (a : Fin m) :
    (a + 1).val = if a.val + 1 = m then 0 else a.val + 1 := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    rw [Fin.val_add_one]
    have h : a = .last _ ↔ a.val + 1 = m + 1 := by rw [Fin.ext_iff, Fin.val_last]; omega
    simp only [h]

private theorem radix {m k : ℕ} [NeZero m] [NeZero k] (a : Fin m) (b : Fin k) :
    finProdFinEquiv (if b + 1 = 0 then a + 1 else a, b + 1) =
      finProdFinEquiv (a, b) + 1 := by
  apply Fin.ext
  rw [val_inc_fin]
  change (b + 1).val + k * (if b + 1 = 0 then a + 1 else a).val =
    if b.val + k * a.val + 1 = m * k then 0 else b.val + k * a.val + 1
  simp only [Fin.ext_iff, val_inc_fin, Fin.val_zero, Nat.mul_comm m k]
  have ha : k * a.val + k ≤ k * m := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ a.isLt
  split
  next hb =>
    rw [ite_eq_left rfl, val_inc_fin]
    split
    next ha =>
      have h := congrArg (k * ·) ha
      rw [Nat.mul_succ] at h
      rw [Nat.mul_zero]
      split <;> omega
    next ha =>
      have h := Nat.mul_lt_mul_of_pos_left
        (show a.val + 1 < m by omega) (NeZero.pos k)
      rw [Nat.mul_succ] at h ⊢
      split <;> omega
  next hb =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    split <;> omega

variable (g : Dial G)

theorem prod_zero :
    (d.prod g).zero n = (d.zero n, g.zero n) := by
  apply ((d.prod g).rank n).injective
  apply Fin.ext
  rw [rank_zero]
  change 0 = (g.rank n (g.zero n)).val + g.N n * (d.rank n (d.zero n)).val
  rw [rank_zero, rank_zero, Fin.val_zero, Fin.val_zero, Nat.mul_zero, Nat.zero_add]

theorem prod_inc [DecidableEq (G n)] (a b) :
    (d.prod g).inc n (a, b) =
      (if g.inc n b = g.zero n then d.inc n a else a, g.inc n b) := by
  apply ((d.prod g).rank n).injective
  rw [rank_inc]
  change finProdFinEquiv (d.rank n a, g.rank n b) + 1 =
    finProdFinEquiv (d.rank n (if g.inc n b = g.zero n then d.inc n a else a),
      g.rank n (g.inc n b))
  have h : g.inc n b = g.zero n ↔ g.rank n b + 1 = 0 := by
    rw [← rank_inc, ← rank_zero]
    exact (g.rank n).injective.eq_iff.symm
  rw [← radix, apply_ite (d.rank n), rank_inc, rank_inc]
  simp only [h]

theorem prod_dec [DecidableEq (G n)] (a b) :
    ((d.prod g).inc n).symm (a, b) =
      (if b = g.zero n then (d.inc n).symm a else a, (g.inc n).symm b) := by
  apply ((d.prod g).inc n).injective
  rw [Equiv.apply_symm_apply, prod_inc, Equiv.apply_symm_apply]
  split
  · rw [Equiv.apply_symm_apply]
  · rfl

variable {d g} {t : Track F} {v : Track G}

theorem Regular.prod (hd : d.Regular t) (hg : g.Regular v) :
    (d.prod g).Regular (t.prod v) where
  zero u :=
    ((hd.zero u).pair (hg.zero u)).congr (fun _ => (prod_zero ..).symm)
  inc := by
    intro α I X w u p h
    classical
    have h' := hg.inc h.snd
    exact ((Source.Has.ite (h'.eq (hg.zero u)) (hd.inc h.fst) h.fst).pair h').congr
      (fun x => (prod_inc d _ g (p x).1 (p x).2).symm)
  dec := by
    intro α I X w u p h
    classical
    exact ((Source.Has.ite (h.snd.eq (hg.zero u)) (hd.dec h.fst) h.fst).pair
      (hg.dec h.snd)).congr (fun x => (prod_dec d _ g (p x).1 (p x).2).symm)

/-! ### Transport -/

variable (d) (e : ∀ n, G n ≃ F n)

def via : Dial G :=
  ⟨d.N, d.pos, fun n => (e n).trans (d.rank n)⟩

variable {d}
theorem Regular.via (hd : d.Regular t)
    (h : v.Map t (fun n => e n)) (k : t.Map v (fun n => (e n).symm)) :
    (d.via e).Regular v where
  zero u := k (hd.zero u)
  inc := by
    intro α I X w u z hz
    exact k (hd.inc (h hz))
  dec := by
    intro α I X w u z hz
    exact k (hd.dec (h hz))

end Dial

namespace Track

def Dialable (t : Track F) := ∃ d : Dial F, d.Regular t

variable {t : Track F} {v : Track G}

theorem dialable_rep (A : Type) [Finite A] [Nonempty A] : (rep A).Dialable := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨_, Dial.regular_const (Nat.zero_lt_of_lt (e a).isLt) e⟩

theorem dialable_bits : bits.Dialable := ⟨_, Dial.bits_regular⟩

theorem Dialable.prod (ht : t.Dialable) (hv : v.Dialable) : (t.prod v).Dialable := by
  obtain ⟨d, hd⟩ := ht
  obtain ⟨g, hg⟩ := hv
  exact ⟨_, hd.prod hg⟩

theorem Dialable.via (ht : t.Dialable) (e : ∀ n, G n ≃ F n)
    (h : v.Map t (fun n => e n)) (k : t.Map v (fun n => (e n).symm)) :
    v.Dialable := by
  obtain ⟨d, hd⟩ := ht
  exact ⟨_, hd.via e h k⟩

open Source

private theorem Dialable.arr_fin (ht : t.Dialable) (m : ℕ) : (t.arr (Fin m)).Dialable := by
  induction m with
  | zero =>
    let e (n) : (Fin 0 → F n) ≃ Unit :=
      ⟨fun _ => (), fun _ => Fin.elim0, fun _ => funext (fun i => Fin.elim0 i), fun _ => rfl⟩
    apply (dialable_rep Unit).via e
    · intro α I X w u z hz
      exact (Scalar.const ()).has
    · intro α I X w u z hz
      exact Has.pi (fun i => Fin.elim0 i)
  | succ m ih =>
    apply (ht.prod ih).via (fun n => (Fin.consEquiv (fun _ => F n)).symm)
    · intro α I X w u z hz
      have h : u.Has (t.arr (Fin m)) (fun x i => z x i.succ) :=
        Has.pi (fun i => hz.get i.succ)
      exact (hz.get 0).pair h
    · intro α I X w u z hz
      apply Has.pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hz.fst
      · exact hz.snd.get j

theorem Dialable.arr (ht : t.Dialable) (ι : Type) [Finite ι] : (t.arr ι).Dialable := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  apply (ht.arr_fin m).via (fun n => e.arrowCongr (Equiv.refl _))
  · intro α I X w u z hz
    exact Has.pi (fun i => hz.get (e.symm i))
  · intro α I X w u z hz
    exact Has.pi (fun i => hz.get (e i))

end Track

end

/-! ## Counted loops -/

open Source

variable {w : α → ℕ} {F G : ℕ → Type}

/-- A track packed with no extra tag. -/
@[expose] def Track.box (t : Track F) (hw : ∀ x, 0 < w x)
    (z : ∀ x, F (w x)) : Source w Unit t.Cell :=
  ⟨fun _ => (), fun x => t.cells (z x), hw⟩

theorem Track.has_box (t : Track F) (hw : ∀ x, 0 < w x) (z : ∀ x, F (w x)) :
    (t.box hw z).Has t z :=
  (t.box hw z).cells_vec

theorem box_regular {t : Track F} {v : Track G} {hw : ∀ x, 0 < w x}
    {z : ∀ x, F (w x)} {y : ∀ x, G (w x)}
    (f : (t.box hw z).Has v y) (g : (v.box hw y).Has t z) :
    (t.box hw z).Can (v.box hw y) span :=
  can_regular (Scalar.const ()) f.vec (Scalar.const ()) g.vec

namespace Dial

/-- Time to iterate with an optional tick at each step. -/
@[expose] def time (d : Dial G) (n : ℕ) : ℕ :=
  span n + ((span n + 1 + span n) * d.N n) + span n

section

variable (d : Dial G) {t : Track F} {v : Track G}
variable {step back : ∀ n, F n → F n}
  {tick : ∀ n, F n × G n → Bool}

/- Enter/leave through the external port at counter zero. -/
open Classical in
private def port (n) (z : G n) : Unit ⊕ Unit :=
  if z = d.zero n then .inl () else .inr ()

variable {d} (hd : d.Regular v)

include hd

private theorem scalar_port {I : Type} {u : Source w I X} {z} (hz : u.Has v z) :
    u.Scalar (fun x => d.port _ (z x)) := by
  classical
  exact ((hz.eq (hd.zero u)).map
    (fun b => bif b then Sum.inl () else Sum.inr ())).congr
    (fun x => by simp [port])

omit hd
private def marked (d : Dial G) (t : Track F) (v : Track G) (hw : ∀ x, 0 < w x)
    (z : ∀ x, F (w x) × G (w x)) : Source w (Unit ⊕ Unit) (t.prod v).Cell :=
  ⟨fun x => d.port _ (z x).2, fun x => (t.prod v).cells (z x), hw⟩

variable (hf : t.Map t step) (hb : t.Map t back)
  (inv : ∀ n, LeftInverse (back n) (step n))
  (he : (t.prod v).Map (.rep Bool) tick)

include hd hf hb inv he

private theorem body (hw : ∀ x, 0 < w x)
    (z z' : ∀ x, F (w x) × G (w x))
    (hz : ∀ x, (step _ (z x).1, d.inc _ (z x).2) = z' x) :
    (marked d t v hw z).Can (marked d t v hw z')
      (fun n => span n + 1 + span n) (fun x => (tick _ (z x)).toNat) := by
  let p := marked d t v hw z
  let q := marked d t v hw z'
  let m : Source w Bool (t.prod v).Cell := ⟨fun x => tick _ (z x), p.cells, hw⟩
  have hp : p.Has (t.prod v) z := p.cells_vec
  have hm : m.Has (t.prod v) z := m.cells_vec
  have hq : q.Has (t.prod v) z' := q.cells_vec
  have a : p.Can m span :=
    can_regular (he hp).scalar hp.vec (scalar_port hd hm.snd) hm.vec
  have b : m.Can q span := by
    have fq := ((hf hm.fst).pair (hd.inc hm.snd)).congr hz
    have bm : q.Has (t.prod v) z := by
      refine ((hb hq.fst).pair (hd.dec hq.snd)).congr (fun x => ?_)
      rw [← hz]
      exact Prod.ext (inv _ _) ((d.inc _).symm_apply_apply _)
    exact can_regular (scalar_port hd fq.snd) fq.vec (he bm).scalar bm.vec
  exact ((a.seq (can_emit (u := m) id)).seq b).congr (fun _ => rfl) (fun _ => Nat.zero_add _)

end

private theorem through {D : Type}
    (g : Program D (Unit ⊕ Unit) (Unit ⊕ Unit))
    (L t : ℕ) (hL : 0 < L)
    (p : ℕ → Unit ⊕ Unit) (z : ℕ → Tape D) (c total : ℕ → ℕ)
    (p0 : p 0 = .inl ()) (pL : p L = .inl ())
    (pi : ∀ i, 0 < i → i < L → p i = .inr ())
    (c0 : total 0 = 0)
    (ci : ∀ i, i < L → total (i + 1) = total i + c i)
    (h : ∀ i, i < L →
      Pass g (p i) (z i) (p (i + 1)) (z (i + 1)) t (c i)) :
    Pass (repeatOn g) () (z 0) () (z L) (t * L) (total L) := by
  suffices aux : ∀ i, 0 < i → i ≤ L →
      Again g (p 0) (z 0) (p i) (z i) (t * i) (total i) by
    have a := aux L hL (Nat.le_refl _)
    rw [p0, pL] at a
    exact a.pass
  intro i
  induction i with
  | zero => intro hi; exact (Nat.lt_irrefl _ hi).elim
  | succ i ih =>
    intro _ hi
    rw [Nat.mul_succ, ci i hi]
    have b := (h i hi).again
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [Nat.mul_zero, c0, Nat.zero_add t, Nat.zero_add (c _)]
      exact b
    · have a := ih hpos (Nat.le_of_lt hi)
      rw [pi i hpos hi] at a b
      exact a.join b

variable {d : Dial G} {t : Track F} {v : Track G}

private theorem prepare (hd : d.Regular v)
    (hw : ∀ x, 0 < w x) (z : ∀ x, F (w x)) :
    (t.box hw z).Can ((t.prod v).box hw (fun x => (z x, d.zero _))) span :=
  box_regular ((t.has_box hw z).pair (hd.zero _)) ((t.prod v).has_box ..).fst

/-- Iterate a reversible step a full dial period. State and initial value
are arbitrary; the step, its left inverse, and tick decision (also allowed
to depend on dial) must be regular. Tick count is specified via any explicit
running total. -/
theorem iterate
    (hd : d.Regular v)
    {step back : ∀ n, F n → F n}
    {tick : ∀ n, F n × G n → Bool}
    (hf : t.Map t step) (hb : t.Map t back)
    (inv : ∀ n, LeftInverse (back n) (step n))
    (he : (t.prod v).Map (.rep Bool) tick)
    (hw : ∀ x, 0 < w x) (z : ∀ x, F (w x)) (total : α → ℕ → ℕ)
    (c0 : ∀ x, total x 0 = 0)
    (cs : ∀ x i, i < d.N (w x) → total x (i + 1) = total x i +
      (tick _ ((step _)^[i] (z x), d.showAt _ i)).toNat) :
    (t.box hw z).Can
      (t.box hw (fun x => (step _)^[d.N (w x)] (z x)))
      d.time (fun x => total x (d.N (w x))) := by
  let walk := fun x i => (step _)^[i] (z x)
  let pair := fun x i => (walk x i, d.showAt (w x) i)
  have hbody := body hd hf hb inv he
    (w := fun j : α × ℕ => w j.1) (fun j => hw j.1)
    (fun j => pair j.1 j.2) (fun j => pair j.1 (j.2 + 1))
    (fun j => Prod.ext (iterate_succ_apply' ..).symm (d.showAt_succ ..).symm)
  let y := fun x => walk x (d.N (w x))
  have hloop :
      ((t.prod v).box hw (fun x => (z x, d.zero _))).Can
        ((t.prod v).box hw (fun x => (y x, d.zero _)))
        (fun n => (span n + 1 + span n) * d.N n)
        (fun x => total x (d.N (w x))) := by
    filter_upwards [hbody] with k hk
    obtain ⟨g, hg⟩ := hk
    refine ⟨repeatOn g, fun x => ?_⟩
    let pack := fun p : F (w x) × G (w x) =>
      ((word (ink k ∘ (t.prod v).cells p), []) : Tape _)
    have first : d.port (w x) (d.zero _) = .inl () := ite_eq_left rfl
    have h := through g (d.N (w x)) (span (w x) + 1 + span (w x)) (d.pos _)
      (fun i => d.port _ (d.showAt _ i)) (fun i => pack (pair x i))
      (fun i => (tick _ (pair x i)).toNat) (total x)
      first (by rw [showAt_N]; exact first)
      (fun i h h' => ite_eq_right (d.showAt_ne_zero _ h h'))
      (c0 x) (cs x) (fun i _ => hg (x, i))
    rw [show pair x (d.N (w x)) = (y x, d.zero _) from Prod.ext rfl (d.showAt_N _)] at h
    exact h
  exact (((prepare hd hw z).seq hloop).seq (prepare hd hw y).reverse).congr
    (fun _ => rfl) (fun _ => Nat.zero_add _)

end Dial

/-! ### Emitting a prescribed number of ticks -/

private theorem min_step (i m : ℕ) :
    min (i + 1) m = min i m + (decide (i < m)).toNat := by
  rcases Nat.lt_or_ge i m with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.le_of_lt h), decide_eq_true h]
    rfl
  · rw [Nat.min_eq_right (Nat.le_succ_of_le h), Nat.min_eq_right h,
      decide_eq_false (Nat.not_lt_of_ge h)]
    rfl

/-- Tick according to the unsigned value of a word, in fixed time, leaving
the track unchanged. -/
theorem Track.can_tick {t : Track F} {read : ∀ n, F n → BitVec n}
    (hr : t.Map .bits read)
    (hw : ∀ x, 0 < w x) (z : ∀ x, F (w x)) :
    (t.box hw z).Can (t.box hw z) Dial.bits.time (fun x => (read _ (z x)).toNat) := by
  let tick := fun n (p : F n × BitVec n) => p.2.ult (read _ p.1)
  have he : (t.prod .bits).Map (.rep Bool) tick := by
    intro β I X w u p hp
    exact (hp.snd.ult (hr hp.fst)).has
  have hi : t.Map t (fun _ => id) := by
    intro β I X w u x hx
    exact hx
  have h := Dial.iterate Dial.bits_regular hi hi (fun _ _ => rfl) he hw z
    (fun x i => min i (read _ (z x)).toNat) (fun _ => Nat.zero_min _) (by
      intro x i hl
      rw [min_step, Function.iterate_id]
      have h : (Dial.bits.showAt (w x) i).toNat = i :=
        (Dial.bits.rank_showAt ..).trans (Nat.mod_eq_of_lt hl)
      change _ = _ + (decide ((Dial.bits.showAt (w x) i).toNat < (read _ (z x)).toNat)).toNat
      rw [h])
  simp only [Function.iterate_id, id_eq] at h
  exact h.congr (fun _ => rfl)
    (fun x => Nat.min_eq_right (Nat.le_of_lt (read _ (z x)).isLt))

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Series.BJetUnit
public import Mathlib.Tactic.DeriveFintype

/-!
# Invoices for formal curvature calculations

In the junction detection argument (ADS, fabric and belt; cf. F,
oscillator probe analysis) we often use the structure of the formulas
for a coefficient of the Euler density or action in a formal metric
series. E.g., in a frequency estimate one wants

* the exact distribution of the input leaves,
* total differential weight two,
* and, even for a long probe, not paying a background cost more than
  O(length) times.

Here we record these features together, in an *invoice*. This is only
a polynomiality lemma. We can either use the induction principle, i.e.,
do the proof step by step through the additions/multiplications in
the formula, or use an actual expansion into monomials. In particular
the recipe is independent of all the jets: it applies at once to
arbitrary families, say depending on frequencies.

The slots of the polynomial include degree-zero inverse determinant
and volume (in addition to the metric jets). We even allow series
here. So the formulas make sense as polynomials whatever the inputs
are. The inverse and volume recipes use an increment in the determinant,
discarding any degree-zero error. At valid data they reduce directly
to `Series.invM` and `Series.volM`.

All proofs in this file are just algebra, over an arbitrary commutative
ℚ-algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Invoice

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix

/-- Jet indices (derivatives first). -/
inductive Spot
  | v (i j : Fin 4)
  | d (k i j : Fin 4)
  | dd (k l i j : Fin 4)
deriving Fintype, DecidableEq

/-- Input index at each degree. The auxiliary jet is for operators such
as the boundary term in variation. -/
inductive Port
  | metric (a : Spot)
  | di
  | vol
  | lam
  | aux (a : Spot)
deriving Fintype, DecidableEq

def Spot.weight : Spot → ℕ
  | .v .. => 0
  | .d .. => 1
  | .dd .. => 2

def Port.weight : Port → ℕ
  | .metric a => a.weight
  | .aux a => a.weight
  | .lam => 2
  | _ => 0

abbrev Jet (R : Type) := Spot → R

variable {σ R : Type}

namespace Jet

variable (j : Jet R)

def v : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i k => j (.v i k)

def d (a : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i k => j (.d a i k)

def dd (a b : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i k => j (.dd a b i k)

end Jet

/-- Inputs. -/
abbrev File (σ R : Type) := Port → Series σ R

namespace File

variable (f : File σ R)

def g : Jet (Series σ R) :=
  fun a => f (.metric a)

def h : Jet (Series σ R) :=
  fun a => f (.aux a)

variable [CommRing R] [Finite σ]

/-- Drop the degree-zero term. -/
def tail (u : Series σ R) : Series σ R :=
  u - Series.C (u 0)

def delta : Series σ R :=
  tail (f .di * f.g.v.det)

/-- Degree-zero inverse determinant is correct. -/
def Ready : Prop :=
  f .di 0 * f.g.v.det 0 = 1

/-- Inverse recipe. -/
def inv : Matrix (Fin 4) (Fin 4) (Series σ R) :=
  (f .di * Series.inv1 f.delta) • f.g.v.adjugate

variable [Algebra ℚ R]

/-- Volume recipe. -/
def mu : Series σ R :=
  f .vol * Series.sqrt1 EE.half f.delta

def density : Matrix (Fin 4) (Fin 4) (Series σ R) :=
  EE.density (f .lam) f.mu f.g.v f.inv f.g.d f.g.dd

def lagr : Series σ R :=
  EE.lagr (f .lam) f.mu f.inv f.g.d f.g.dd

def boundary : Fin 4 → Series σ R :=
  EE.boundary f.mu f.inv f.g.d f.h.v f.h.d

variable {f}

omit [Algebra ℚ R] in
theorem Ready.delta_eq (h : f.Ready) :
    f.delta = f .di * f.g.v.det - 1 := by
  unfold delta tail
  rw [Series.mul_apply_zero, h, map_one]

omit [Algebra ℚ R] in
theorem Ready.inv_eq (h : f.Ready) :
    f.inv = Series.invM (f .di) f.g.v := by
  unfold inv
  rw [h.delta_eq]
  rfl

theorem Ready.mu_eq (h : f.Ready) :
    f.mu = Series.volM EE.half (f .di) (f .vol) f.g.v := by
  unfold mu
  rw [h.delta_eq]
  rfl

end File

variable [CommRing R] [Algebra ℚ R]

/-- `Recipe n d c x` says `x` has a polynomial recipe with

* total multi-index `n`,
* total differential weight `d`,
* polynomial degree (number of slots used) **at most** `c`.

Used for a fixed ring; the prescription is simultaneous for all
inputs in that ring. -/
inductive Recipe : MI σ → ℕ → ℕ → (File σ R → R) → Prop
  | atom (n) (a : Port) : Recipe n a.weight 1 (fun f => f a n)
  | zero (n d c) : Recipe n d c (fun _ => 0)
  | one : Recipe 0 0 0 (fun _ => 1)
  | half : Recipe 0 0 0 (fun _ => EE.half)
  | mono {n d c c' x} (hx : Recipe n d c x) (h : c ≤ c') : Recipe n d c' x
  | neg {n d c x} (hx : Recipe n d c x) : Recipe n d c (fun f => -x f)
  | add {n d c x y} (hx : Recipe n d c x) (hy : Recipe n d c y) :
      Recipe n d c (fun f => x f + y f)
  | mul {n d c m e b x y} (hx : Recipe n d c x) (hy : Recipe m e b y) :
      Recipe (n+m) (d+e) (c+b) (fun f => x f * y f)

/-! ### Expansion into monomials -/

/-- Monomial data. -/
structure Monomial (σ : Type) where
  index : Type
  [finite : Fintype index]
  factor : ℚ
  port : index → Port
  slot : index → MI σ

attribute [instance] Monomial.finite

namespace Monomial

variable {n m : MI σ} {d c e b : ℕ}

def eval (w : Monomial σ) (f : File σ R) : R :=
  algebraMap ℚ R w.factor * ∏ i, f (w.port i) (w.slot i)

structure Valid (n : MI σ) (d c : ℕ) (w : Monomial σ) : Prop where
  slot : ∑ i, w.slot i = n
  weight : ∑ i, (w.port i).weight = d
  degree : Fintype.card w.index ≤ c

def neg (w : Monomial σ) : Monomial σ :=
  { w with factor := -w.factor }

def mul (w v : Monomial σ) : Monomial σ where
  index := w.index ⊕ v.index
  factor := w.factor * v.factor
  port := Sum.elim w.port v.port
  slot := Sum.elim w.slot v.slot

def ofRat (q : ℚ) : Monomial σ where
  index := Empty
  factor := q
  port := Empty.elim
  slot := Empty.elim

def atom (n : MI σ) (a : Port) : Monomial σ where
  index := Unit
  factor := 1
  port _ := a
  slot _ := n

variable {w v : Monomial σ}

theorem Valid.mul (hw : Valid n d c w) (hv : Valid m e b v) :
    Valid (n+m) (d+e) (c+b) (w.mul v) where
  slot := by
    change ∑ i, Sum.elim w.slot v.slot i = _
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hw.slot, hv.slot]
  weight := by
    change ∑ i, (Sum.elim w.port v.port i).weight = _
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hw.weight, hv.weight]
  degree := by
    change Fintype.card (w.index ⊕ v.index) ≤ c + b
    rw [Fintype.card_sum]
    exact Nat.add_le_add hw.degree hv.degree

theorem eval_neg (w : Monomial σ) (f : File σ R) : w.neg.eval f = -w.eval f := by
  change algebraMap ℚ R (-w.factor) * _ = _
  rw [map_neg, neg_mul]; rfl

theorem eval_mul (w v : Monomial σ) (f : File σ R) :
    (w.mul v).eval f = w.eval f * v.eval f := by
  change algebraMap ℚ R (w.factor * v.factor) *
    (∏ i, f (Sum.elim w.port v.port i) (Sum.elim w.slot v.slot i)) = _
  simp only [map_mul, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [mul_mul_mul_comm]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem ofRat_valid (q : ℚ) : Valid 0 0 0 (ofRat (σ := σ) q) := by
  constructor <;> simp [ofRat]

set_option backward.isDefEq.respectTransparency.types false in
theorem eval_ofRat (q : ℚ) (f : File σ R) :
    (ofRat q).eval f = algebraMap ℚ R q := by
  simp [eval, ofRat]

end Monomial

open Monomial in
set_option backward.isDefEq.respectTransparency.types false in
theorem Recipe.expand {n : MI σ} {d c : ℕ} {x : File σ R → R}
    (h : Recipe n d c x) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → Monomial σ),
      (∀ i, Valid n d c (w i)) ∧ ∀ f, x f = ∑ i, (w i).eval f := by
  induction h with
  | atom n a =>
    refine ⟨Unit, inferInstance, fun _ => Monomial.atom n a, fun _ => ?_, fun f => ?_⟩
    · constructor <;> simp [Monomial.atom]
    · simp [eval, Monomial.atom]
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, fun i => (nomatch i), fun _ => by simp⟩
  | one =>
    exact ⟨Unit, inferInstance, fun _ => ofRat 1, fun _ => ofRat_valid _,
      fun _ => by simp [eval_ofRat]⟩
  | half =>
    exact ⟨Unit, inferInstance, fun _ => ofRat 2⁻¹, fun _ => ofRat_valid _,
      fun _ => by simp [eval_ofRat, EE.half]⟩
  | mono _ hb ih =>
    obtain ⟨ι, fi, w, h, e⟩ := ih
    exact ⟨ι, fi, w, fun i => ⟨(h i).slot, (h i).weight, (h i).degree.trans hb⟩, e⟩
  | neg _ ih =>
    obtain ⟨ι, fi, w, h, e⟩ := ih
    exact ⟨ι, fi, fun i => (w i).neg,
      fun i => ⟨(h i).slot, (h i).weight, (h i).degree⟩, fun _ => by simp [eval_neg, e]⟩
  | add _ _ ih jh =>
    obtain ⟨ι, fi, w, h, e⟩ := ih
    obtain ⟨κ, fj, v, g, t⟩ := jh
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim w v, ?_, ?_⟩
    · rintro (i|j)
      · exact h i
      · exact g j
    simp [e, t, Fintype.sum_sum_type]
  | mul _ _ ih jh =>
    obtain ⟨ι, fi, w, h, e⟩ := ih
    obtain ⟨κ, fj, v, g, t⟩ := jh
    exact ⟨ι × κ, inferInstance, fun p => (w p.1).mul (v p.2),
      fun p => (h p.1).mul (g p.2),
      fun _ => by
        simp only [e, t, Finset.sum_mul]
        simp only [Finset.mul_sum, Fintype.sum_prod_type, eval_mul]⟩

/-! ### Recipe calculus for series -/

/-- Allow an additive degree budget `w` per letter. -/
def Rate [Finite σ] (w d c : ℕ) (x : File σ R → Series σ R) : Prop :=
  ∀ n, Recipe n d (c + w * n.size) (fun f => x f n)

namespace Rate

variable [Finite σ] {w d e c b : ℕ} {x y : File σ R → Series σ R}

theorem mono (hx : Rate w d c x) (h : c ≤ b) : Rate w d b x :=
  fun n => (hx n).mono (Nat.add_le_add_right h _)

theorem atom (a : Port) : Rate w a.weight 1 (fun f : File σ R => f a) :=
  fun n => (Recipe.atom n a).mono (Nat.le_add_right _ _)

theorem zero : Rate w d c (fun _ : File σ R => 0) :=
  fun n => Recipe.zero n d _

theorem one : Rate w 0 0 (fun _ : File σ R => 1) := by
  intro n
  by_cases h : n = 0
  · subst n
    simp only [Series.one_apply_zero, MI.size_zero, mul_zero, add_zero]
    exact Recipe.one
  · simp only [Series.one_apply_ne h]
    exact Recipe.zero ..

theorem half : Rate w 0 0 (fun _ : File σ R => EE.half) := by
  intro n
  change Recipe n 0 _ (fun _ => Series.C (R := R) EE.half n)
  classical
  by_cases h : n = 0
  · subst n
    simp only [Series.C_zero, MI.size_zero, mul_zero, add_zero]
    exact Recipe.half
  · simp only [Series.C_apply, ite_eq_right h]
    exact Recipe.zero ..

theorem neg (hx : Rate w d c x) :
    Rate w d c (fun f => -x f) := fun n => (hx n).neg

theorem add (hx : Rate w d c x) (hy : Rate w d c y) :
    Rate w d c (fun f => x f + y f) := fun n => (hx n).add (hy n)

theorem sub (hx : Rate w d c x) (hy : Rate w d c y) :
    Rate w d c (fun f => x f - y f) := by
  simp only [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul (hx : Rate w d c x) (hy : Rate w e b y) :
    Rate w (d+e) (c+b) (fun f => x f * y f) := by
  intro n
  simp only [Series.mul_apply]
  classical
  suffices ∀ s ⊆ MI.split n, Recipe n (d+e) (c+b + w * n.size)
      (fun f => ∑ p ∈ s, x f p.1 * y f p.2) from this _ le_rfl
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact Recipe.zero ..
  | @insert p s hp ih =>
    intro h
    simp only [Finset.sum_insert hp]
    refine Recipe.add ?_ (ih ((Finset.subset_insert _ _).trans h))
    have hmn : p.1 + p.2 = n := MI.mem_split.mp (h (Finset.mem_insert_self ..))
    rw [← hmn, MI.size_add, mul_add, add_add_add_comm]
    exact (hx p.1).mul (hy p.2)

theorem two : Rate w 0 0 (fun _ : File σ R => 2) := by
  simp only [← one_add_one_eq_two]
  exact one.add one

theorem natCast (n : ℕ) : Rate w 0 0 (fun _ : File σ R => n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero]
    exact zero
  | succ n h =>
    simp only [Nat.cast_succ]
    exact h.add one

theorem intCast (n : ℤ) : Rate w 0 0 (fun _ : File σ R => n) := by
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact natCast _
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) from rfl]
    simp only [Int.cast_neg, Int.cast_natCast]
    exact (natCast _).neg

theorem sum {ι : Type} [Fintype ι] {f : File σ R → ι → Series σ R}
    (h : ∀ i, Rate w d c (fun a => f a i)) :
    Rate w d c (fun a => ∑ i, f a i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem prod {ι : Type} [Fintype ι] {f : File σ R → ι → Series σ R}
    (h : ∀ i, Rate w 0 1 (fun a => f a i)) :
    Rate w 0 (Fintype.card ι) (fun a => ∏ i, f a i) := by
  classical
  rw [← Finset.card_univ]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    exact one
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, add_comm]
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem tail (hx : Rate 0 d w x) :
    Rate w d 0 (fun f => File.tail (x f)) := by
  intro n
  by_cases h : n = 0
  · subst n
    simp only [File.tail, Series.sub_apply, Series.C_zero, sub_self]
    exact Recipe.zero ..
  · classical
    simp only [File.tail, Series.sub_apply, Series.C_apply, ite_eq_right h, sub_zero, zero_add]
    refine (hx n).mono ?_
    rw [zero_mul, add_zero]
    exact Nat.le_mul_of_pos_right _ (MI.size_pos.mpr h)

theorem inv1 (hx : Rate w 0 0 x) :
    Rate w 0 0 (fun f => Series.inv1 (x f)) := by
  have hi k : Rate w 0 0 (fun f => Series.inv1It k (x f)) := by
    induction k with
    | zero => exact one
    | succ _ h => exact one.sub (hx.mul h)
  exact fun n => hi _ n

theorem sqrt1 (hx : Rate w 0 0 x) :
    Rate w 0 0 (fun f => Series.sqrt1 EE.half (x f)) := by
  have hi k : Rate w 0 0 (fun f => Series.sqrt1Tail k EE.half (x f)) := by
    induction k with
    | zero => exact zero
    | succ _ h => exact half.mul (hx.sub (h.mul h))
  unfold Series.sqrt1
  exact one.add (fun n => hi _ n)

/-! ### Inverse and volume -/

private theorem g (i j) : Rate w 0 1 (fun f : File σ R => f.g.v i j) :=
  atom (.metric (.v i j))

private theorem det {a : File σ R → Matrix (Fin 4) (Fin 4) (Series σ R)}
    (h : ∀ i j, Rate w 0 1 (fun f => a f i j)) :
    Rate w 0 4 (fun f => (a f).det) := by
  simp only [Matrix.det_apply']
  refine sum fun s => ?_
  exact (intCast _).mul (by
    simpa only [Fintype.card_fin] using prod (fun i => h (s i) i))

private theorem adj (i j : Fin 4) :
    Rate w 0 4 (fun f : File σ R => f.g.v.adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply det
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    by_cases hl : l = i
    · subst l
      simp only [Pi.single_eq_same]
      exact one.mono (by decide)
    · simp only [Pi.single_eq_of_ne hl]
      exact zero
  · simp only [Matrix.updateRow_ne hk]
    exact g k l

theorem delta : Rate 5 0 0 (fun f : File σ R => f.delta) :=
  tail ((atom .di).mul (det g))

theorem inv (i j : Fin 4) : Rate 5 0 5 (fun f : File σ R => f.inv i j) :=
  ((atom .di).mul delta.inv1).mul (adj i j)

theorem mu : Rate 5 0 1 (fun f : File σ R => f.mu) :=
  (atom .vol).mul delta.sqrt1

/-! ### Curvature -/

private theorem dg (k i j) : Rate 5 1 1 (fun f : File σ R => f.g.d k i j) :=
  atom (.metric (.d k i j))

private theorem ddg (k l i j) : Rate 5 2 1 (fun f : File σ R => f.g.dd k l i j) :=
  atom (.metric (.dd k l i j))

abbrev Mat (σ R : Type) := Matrix (Fin 4) (Fin 4) (Series σ R)

private theorem Mm {u v : File σ R → Mat σ R}
    (hu : ∀ i j, Rate 5 d c (fun f => u f i j))
    (hv : ∀ i j, Rate 5 e b (fun f => v f i j)) (i j) :
    Rate 5 (d+e) (c+b) (fun f => (u f * v f) i j) := by
  simp only [Matrix.mul_apply]
  exact sum fun k => (hu i k).mul (hv k j)

private theorem raise {v : File σ R → Mat σ R}
    (hv : ∀ i j, Rate 5 d c (fun f => v f i j)) (i j) :
    Rate 5 d (5+c+5) (fun f => EE.raise f.inv (v f) i j) := by
  simpa only [zero_add, add_zero, EE.raise] using Mm (Mm inv hv) inv i j

private theorem Christ {u : File σ R → Mat σ R} {z : File σ R → Fin 4 → Mat σ R}
    (hu : ∀ i j, Rate 5 d c (fun f => u f i j))
    (hz : ∀ i j k, Rate 5 e b (fun f => z f i j k)) (i j k) :
    Rate 5 (d+e) (c+b) (fun f => EE.christ (u f) (z f) i j k) := by
  rw [← zero_add (d+e), ← zero_add (c+b)]
  unfold EE.christ
  exact half.mul (sum fun l => (hu i l).mul (((hz j k l).add (hz k j l)).sub (hz l j k)))

private theorem christ (i j k) :
    Rate 5 1 6 (fun f : File σ R => EE.christ f.inv f.g.d i j k) :=
  Christ inv dg i j k

private theorem linChrist {v : File σ R → Mat σ R} {z : File σ R → Fin 4 → Mat σ R}
    (hv : ∀ i j, Rate 5 d 1 (fun f => v f i j))
    (hz : ∀ i j k, Rate 5 (d+1) 1 (fun f => z f i j k)) (i j k) :
    Rate 5 (d+1) 12 (fun f => EE.linChrist f.inv f.g.d (v f) (z f) i j k) := by
  have h := Christ inv hz i j k
  rw [zero_add] at h
  refine add (h.mono (by decide)) ?_
  exact Christ (fun i j => (raise hv i j).neg) dg i j k

private theorem dChrist (i j k l) :
    Rate 5 2 12 (fun f : File σ R => EE.dChrist f.inv f.g.d f.g.dd i j k l) :=
  linChrist (dg i) (ddg i) j k l

private theorem riemann (i j k l) :
    Rate 5 2 12 (fun f : File σ R => EE.riemannUp f.inv f.g.d f.g.dd i j k l) := by
  simp only [EE.riemannUp, Pi.add_apply, EE.curl, EE.wedge]
  exact add ((dChrist k i l j).sub (dChrist l i k j))
    (sum fun a => ((christ i k a).mul (christ a l j)).sub ((christ i l a).mul (christ a k j)))

private theorem ricci (i j) :
    Rate 5 2 12 (fun f : File σ R => EE.ricci f.inv f.g.d f.g.dd i j) := by
  simp only [EE.ricci, EE.contract, Matrix.of_apply]
  exact sum fun k => riemann k i k j

private theorem scalar :
    Rate 5 2 17 (fun f : File σ R => EE.scalar f.inv f.g.d f.g.dd) := by
  unfold EE.scalar EE.pair
  exact sum fun i => sum fun j => (inv i j).mul (ricci i j)

private theorem einstein (i j) :
    Rate 5 2 18 (fun f : File σ R =>
      EE.einstein (f .lam) f.g.v f.inv f.g.d f.g.dd i j) := by
  simp only [EE.einstein, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact add ((ricci i j).mono (by decide))
    ((sub ((atom .lam).mono (by decide)) (half.mul scalar)).mul (g i j))

theorem density (i j) :
    Rate 5 2 29 (fun f : File σ R => f.density i j) :=
  (two.mul mu).mul (raise einstein i j)

theorem lagr :
    Rate 5 2 18 (fun f : File σ R => f.lagr) :=
  (two.neg.mul mu).mul (scalar.sub ((two.mul (atom .lam)).mono (by decide)))

theorem boundary (i) :
    Rate 5 1 18 (fun f : File σ R => f.boundary i) := by
  have h j k l : Rate 5 1 12 (fun f : File σ R =>
      EE.linChrist f.inv f.g.d f.h.v f.h.d j k l) :=
    linChrist (v := fun f => f.h.v) (z := fun f => f.h.d) (d := 0)
      (fun x y => atom (.aux (.v x y))) (fun x y z => atom (.aux (.d x y z))) j k l
  simp only [File.boundary, EE.boundary]
  exact (two.neg.mul mu).mul (sum fun a => sum fun b =>
    ((inv a b).mul (h i a b)).sub ((inv i a).mul (h b a b)))

end Rate

/-! ### The recipes -/

variable [Finite σ]

theorem density (n : MI σ) (i j) :
    Recipe n 2 (29 + 5 * n.size) (fun f : File σ R => f.density i j n) :=
  Rate.density i j n

theorem lagr (n : MI σ) :
    Recipe n 2 (18 + 5 * n.size) (fun f : File σ R => f.lagr n) :=
  Rate.lagr n

theorem boundary (n : MI σ) (i) :
    Recipe n 1 (18 + 5 * n.size) (fun f : File σ R => f.boundary i n) :=
  Rate.boundary i n

/-! ### Variations

Put one perturbation in each variable, for computing linear,
quadratic or higher variations. The differential weight budget for
an entry of the resulting operator also counts the differentiations
on its arguments. -/

/-- Degree-zero data. -/
abbrev Base (R : Type) := Port → R

/-- Background with metric jet, inverse determinant and volume data
(and cosmological term). -/
def base (lam di vol : R) (g : Jet R) : Base R
  | .metric a => g a
  | .lam => lam
  | .di => di
  | .vol => vol
  | .aux _ => 0

open Classical in
/-- One metric variation for each variable. -/
def cube (r : Base R) (h : σ → Jet R) : File σ R :=
  fun a => ⟨fun n =>
    if n = 0 then r a else
    if e : ∃ i, MI.basis i = n then base 0 0 0 (h e.choose) a
    else 0⟩

section Cube

variable (r : Base R) (h : σ → Jet R)

omit [Algebra ℚ R] [Finite σ] in
theorem cube_zero (a : Port) : cube r h a 0 = r a :=
  ite_eq_left rfl

omit [Algebra ℚ R] [Finite σ] in
theorem cube_basis (i : σ) (a : Port) :
    cube r h a (MI.basis i) = base 0 0 0 (h i) a := by
  have e : ∃ j, MI.basis j = MI.basis i := ⟨i, rfl⟩
  simp only [cube, ite_eq_right (MI.basis_ne_zero i), dite_eq_left e,
    MI.basis_inj.mp e.choose_spec]

omit [Algebra ℚ R] [Finite σ] in
theorem cube_other {n : MI σ} (hn : n ≠ 0) (hn' : ¬∃ i, MI.basis i = n) (a : Port) :
    cube r h a n = 0 := by
  simp only [cube, ite_eq_right hn, dite_eq_right hn']

end Cube

section Expand

variable {n : MI σ} {d c : ℕ} {x : File σ R → R}

omit [Finite σ] in
/-- A recipe depends only on atoms in its degree box (and
differential weight bound). -/
theorem Recipe.congr (h : Recipe n d c x) {f g : File σ R}
    (hfg : ∀ k, k ≤ n → ∀ a : Port, a.weight ≤ d → f a k = g a k) :
    x f = x g := by
  induction h with
  | atom => exact hfg _ le_rfl _ le_rfl
  | zero => rfl
  | one => rfl
  | half => rfl
  | mono _ _ ih => exact ih hfg
  | neg _ ih => exact congrArg _ (ih hfg)
  | add _ _ ih jh => exact congrArg₂ _ (ih hfg) (jh hfg)
  | mul _ _ ih jh =>
    exact congrArg₂ _
      (ih fun k hk a ha =>
        hfg k (hk.trans le_self_add) a (ha.trans le_self_add))
      (jh fun k hk a ha =>
        hfg k (hk.trans le_add_self) a (ha.trans le_add_self))

omit [Finite σ] in
theorem Recipe.insensitive (hx : Recipe n d c x)
    (r : Base R) (h g : σ → Jet R) (i : σ)
    (hi : n i = 0) (he : ∀ j, j ≠ i → h j = g j) :
    x (cube r h) = x (cube r g) := by
  apply hx.congr
  intro k hk a _
  by_cases hk0 : k = 0
  · subst k
    rw [cube_zero, cube_zero]
  by_cases hk1 : ∃ j, MI.basis j = k
  · obtain ⟨j, rfl⟩ := hk1
    have hji : j ≠ i := by
      rintro rfl
      exact Nat.ne_of_gt (MI.basis_le_iff.mp hk) hi
    rw [cube_basis, cube_basis, he _ hji]
  rw [cube_other _ _ hk0 hk1, cube_other _ _ hk0 hk1]

/-- A single-entry jet. -/
def Jet.unit (a : Spot) : Jet R := Pi.single a 1

omit [Finite σ] in
theorem Recipe.open_slot (hx : Recipe n d c x)
    (r : Base R) (v : σ → Jet R) (i : σ) (slice : Spot → σ → Jet R)
    (same : ∀ a j, j ≠ i → slice a j = v j)
    (pin : ∀ a, slice a i = Jet.unit a)
    (hi : n i = 1) :
    x (cube r v) = ∑ a, x (cube r (slice a)) * v i a := by
  induction hx with
  | atom n b =>
    by_cases h : ∃ j, MI.basis j = n
    · obtain ⟨j, rfl⟩ := h
      have : i = j := by
        by_contra hij
        rw [MI.basis_ne hij] at hi
        contradiction
      subst j
      simp only [cube_basis, pin]
      cases b
      · simp [base, Jet.unit, Pi.single_apply]
      all_goals simp [base]
    · have hn : n ≠ 0 := by rintro rfl; contradiction
      simp [cube_other _ _ hn h]
  | zero => simp
  | one => contradiction
  | half => contradiction
  | mono _ _ ih => exact ih hi
  | neg _ ih => simp only [neg_mul, Finset.sum_neg_distrib, ih hi]
  | add _ _ ih jh => simp only [add_mul, Finset.sum_add_distrib, ih hi, jh hi]
  | @mul n _ _ m _ _ x y hx hy ih jh =>
    rw [Pi.add_apply] at hi
    change x _ * y _ = _
    by_cases h : n i = 0
    · rw [jh (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [hx.insensitive _ _ _ _ h (same a), mul_assoc]
    · have h' : m i = 0 := by omega
      rw [ih (by omega), Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [hy.insensitive _ _ _ _ h' (same a), mul_right_comm]

end Expand

/-- Coefficient recipes in the background data only. -/
inductive Coeff : ℕ → ℕ → (Base R → R) → Prop
  | atom (a : Port) : Coeff a.weight 1 (fun r => r a)
  | zero (d c) : Coeff d c (fun _ => 0)
  | one : Coeff 0 0 (fun _ => 1)
  | half : Coeff 0 0 (fun _ => EE.half)
  | mono {d c c' x} (hx : Coeff d c x) (h : c ≤ c') : Coeff d c' x
  | neg {d c x} (hx : Coeff d c x) : Coeff d c (fun r => -x r)
  | add {d c x y} (hx : Coeff d c x) (hy : Coeff d c y) :
      Coeff d c (fun r => x r + y r)
  | mul {d c e b x y} (hx : Coeff d c x) (hy : Coeff e b y) :
      Coeff (d+e) (c+b) (fun r => x r * y r)

/-- A background polynomial of weight `d - p` (zero if negative).
`p` accounts for the slots of the arguments. -/
structure Kernel (d p c : ℕ) (x : Base R → R) : Prop where
  recipe : Coeff (d-p) c x
  zero_of_lt : d < p → ∀ r, x r = 0

section Expand

variable {n : MI σ} {d c : ℕ} {x : File σ R → R}

namespace Kernel

variable {p e b q : ℕ} {a z : Base R → R}

theorem zero (d p c : ℕ) : Kernel d p c (fun _ : Base R => 0) :=
  ⟨.zero _ _, fun _ _ => rfl⟩

theorem mul (ha : Kernel d p c a) (hz : Kernel e q b z) :
    Kernel (d+e) (p+q) (c+b) (fun r => a r * z r) := by
  by_cases h : d < p
  · simp only [ha.zero_of_lt h, zero_mul]
    exact zero ..
  by_cases k : e < q
  · simp only [hz.zero_of_lt k, mul_zero]
    exact zero ..
  exact ⟨by rw [show d+e-(p+q) = d-p+(e-q) by omega]; exact .mul ha.recipe hz.recipe,
    by omega⟩

end Kernel

private theorem Kernel.single (a : Port) (s : Spot) :
    Kernel a.weight s.weight 1 (fun _ : Base R => base 0 0 0 (Jet.unit s) a) := by
  cases a
  case metric b =>
    change Kernel b.weight s.weight 1 (fun _ : Base R => (Jet.unit s : Jet R) b)
    by_cases hp : b = s
    · subst b
      unfold Jet.unit
      rw [Pi.single_eq_same]
      refine ⟨?_, fun h => (lt_irrefl _ h).elim⟩
      rw [Nat.sub_self]
      exact Coeff.one.mono (by decide)
    · unfold Jet.unit
      rw [Pi.single_eq_of_ne hp]
      exact .zero ..
  all_goals exact Kernel.zero _ _ _

theorem Recipe.kernel (h : Recipe n d c x) (pick : σ → Spot) :
    Kernel d (MI.weight (fun i => (pick i).weight) n) c
      (fun r => x (cube r (fun i => Jet.unit (pick i)))) := by
  induction h with
  | atom n a =>
    by_cases hn : n = 0
    · subst n
      simp only [cube_zero, MI.weight_zero]
      exact ⟨.atom _, by omega⟩
    by_cases h : ∃ i, MI.basis i = n
    · obtain ⟨i, rfl⟩ := h
      simp only [cube_basis, MI.weight_basis]
      exact Kernel.single ..
    simp only [cube_other _ _ hn h]
    exact .zero ..
  | zero => exact .zero ..
  | one =>
    rw [MI.weight_zero]
    exact ⟨.one, by omega⟩
  | half =>
    rw [MI.weight_zero]
    exact ⟨.half, by omega⟩
  | mono _ hk ih => exact ⟨.mono ih.recipe hk, ih.zero_of_lt⟩
  | neg _ ih =>
    exact ⟨.neg ih.recipe, fun h r => by simp only [ih.zero_of_lt h, neg_zero]⟩
  | add _ _ ih jh =>
    exact ⟨.add ih.recipe jh.recipe, fun h r => by simp only [ih.zero_of_lt h,
      jh.zero_of_lt h, add_zero]⟩
  | mul _ _ ih jh =>
    rw [MI.weight_add]
    exact .mul ih jh

end Expand

/-! ### Linear and bilinear operators -/

/-- Linear density by formal recipe. -/
def L (r : Base R) (v : Jet R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    (cube r (fun _ : Unit => v)).density i j (MI.basis ())

/-- Bool-indexed pair. -/
def duo {A : Type} (x y : A) (z : Bool) : A :=
  match z with
  | false => x
  | true => y

/-- Second variation of density (bilinear; no factorial). -/
def B (r : Base R) (v t : Jet R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    (cube r (duo v t)).density i j (MI.basis false + MI.basis true)

def Lc (a : Spot) (r : Base R) : Matrix (Fin 4) (Fin 4) R :=
  L r (Jet.unit a)

def Bc (a b : Spot) (r : Base R) : Matrix (Fin 4) (Fin 4) R :=
  B r (Jet.unit a) (Jet.unit b)

theorem expand_L (r : Base R) (v : Jet R) (i j) :
    L r v i j = ∑ a, Lc a r i j * v a :=
  (density (MI.basis ()) i j).open_slot r (fun _ => v) ()
    (fun a _ => Jet.unit a) (fun _ _ h => (h rfl).elim)
    (fun _ => rfl) (MI.basis_self ())

theorem kernel_L (a : Spot) (i j) :
    Kernel 2 a.weight 34 (fun r : Base R => Lc a r i j) := by
  have e := (density (R := R) (MI.basis ()) i j).kernel (fun _ => a)
  rw [MI.weight_basis, MI.size_basis] at e
  exact e

theorem expand_B (r : Base R) (v t : Jet R) (i j) :
    B r v t i j = ∑ a, ∑ b, Bc a b r i j * v a * t b := by
  have h := density (R := R) (MI.basis false + MI.basis true) i j
  refine (h.open_slot r (duo v t) false (fun a => duo (Jet.unit a) t)
    (by rintro _ (_|_) h <;> [contradiction; rfl])
    (fun _ => rfl) (by simp [MI.basis_apply])).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (congrArg (· * (duo v t false a))
    (h.open_slot r (duo (Jet.unit a) t) true (fun b => duo (Jet.unit a) (Jet.unit b))
      (by rintro _ (_|_) h <;> [rfl; contradiction])
      (fun _ => rfl) (by simp [MI.basis_apply]))).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => mul_right_comm (Bc a b r i j) (t b) (v a)

theorem kernel_B (a b : Spot) (i j) :
    Kernel 2 (a.weight + b.weight) 39 (fun r : Base R => Bc a b r i j) := by
  have e := (density (R := R) (MI.basis false + MI.basis true) i j).kernel (duo a b)
  rw [MI.weight_add, MI.weight_basis, MI.weight_basis, MI.size_add,
    MI.size_basis, MI.size_basis] at e
  have h : (fun n => Jet.unit (duo a b n)) =
      duo (Jet.unit a) (Jet.unit b : Jet R) := by funext n; cases n <;> rfl
  rw [h] at e
  exact e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Invoice

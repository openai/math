module

public import Mathlib.LinearAlgebra.Span.Defs
public import OAI.RingTheory.ValueField.Ultrapower

/-!
# Rational piecewise linear formulas

A rational piecewise linear formula is built from prescribed `ValueField`-valued
functions by addition, rational scaling and maximum. The inductive predicate
`PiecewiseLinear s P f` says that such a formula in parameters `P` agrees with `f`
on `s`. The main closure properties include extension to a larger domain and
reduction to finitely many parameters.
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

open Set

variable {X : Type*}

/-- `PiecewiseLinear s P f`: on `s`, the function `f` is a rational piecewise linear expression in `P`.
No constant term is allowed, except zero (or parameters representing constants). -/
inductive PiecewiseLinear (s : Set X) (P : Set (X → ValueField)) : (X → ValueField) → Prop
  | zero : PiecewiseLinear s P (fun _ => 0)
  | param {p} : p ∈ P → PiecewiseLinear s P p
  | add {f g} : PiecewiseLinear s P f → PiecewiseLinear s P g → PiecewiseLinear s P (fun x => f x + g x)
  | max {f g} : PiecewiseLinear s P f → PiecewiseLinear s P g → PiecewiseLinear s P (fun x => max (f x) (g x))
  | smul {f} : PiecewiseLinear s P f → (q : ℚ) → PiecewiseLinear s P (fun x => q • f x)
  | congr {f g} : PiecewiseLinear s P f → EqOn f g s → PiecewiseLinear s P g

variable {s t : Set X} {P P' : Set (X → ValueField)} {f g : X → ValueField} {ι : Type*}

/-! ### Closure -/

theorem PiecewiseLinear.neg (hf : PiecewiseLinear s P f) : PiecewiseLinear s P (fun x => -f x) := by
  simpa only [neg_smul, one_smul] using hf.smul (-1)

theorem PiecewiseLinear.sub (hf : PiecewiseLinear s P f) (hg : PiecewiseLinear s P g) :
    PiecewiseLinear s P (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem PiecewiseLinear.min (hf : PiecewiseLinear s P f) (hg : PiecewiseLinear s P g) :
    PiecewiseLinear s P (fun x => min (f x) (g x)) := by
  simpa only [neg_sup, neg_neg] using (hf.neg.max hg.neg).neg

theorem PiecewiseLinear.abs (hf : PiecewiseLinear s P f) :
    PiecewiseLinear s P (fun x => |f x|) := by
  simp only [abs_eq_max_neg]
  exact hf.max hf.neg

theorem PiecewiseLinear.ratCast_mul (hf : PiecewiseLinear s P f) (q : ℚ) :
    PiecewiseLinear s P (fun x => q * f x) := by
  simpa only [Rat.smul_def] using hf.smul q

theorem PiecewiseLinear.div_ratCast (hf : PiecewiseLinear s P f) (q : ℚ) :
    PiecewiseLinear s P (fun x => f x / q) := by
  simpa only [Rat.cast_inv, inv_mul_eq_div] using hf.ratCast_mul q⁻¹

theorem PiecewiseLinear.natCast_mul (hf : PiecewiseLinear s P f) (n : ℕ) :
    PiecewiseLinear s P (fun x => n * f x) := by
  simpa only [Rat.cast_natCast] using hf.ratCast_mul n

theorem PiecewiseLinear.div_natCast (hf : PiecewiseLinear s P f) (n : ℕ) :
    PiecewiseLinear s P (fun x => f x / n) := by
  simpa only [Rat.cast_natCast] using hf.div_ratCast n

theorem PiecewiseLinear.nsmul (hf : PiecewiseLinear s P f) (n : ℕ) :
    PiecewiseLinear s P (fun x => n • f x) := by
  simp only [nsmul_eq_mul]
  exact hf.natCast_mul n

theorem PiecewiseLinear.intCast_mul (hf : PiecewiseLinear s P f) (n : ℤ) :
    PiecewiseLinear s P (fun x => n * f x) := by
  simpa only [Rat.cast_intCast] using hf.ratCast_mul n

theorem PiecewiseLinear.div_intCast (hf : PiecewiseLinear s P f) (n : ℤ) :
    PiecewiseLinear s P (fun x => f x / n) := by
  simpa only [Rat.cast_intCast] using hf.div_ratCast n

theorem PiecewiseLinear.zsmul (hf : PiecewiseLinear s P f) (n : ℤ) :
    PiecewiseLinear s P (fun x => n • f x) := by
  simp only [zsmul_eq_mul]
  exact hf.intCast_mul n

theorem PiecewiseLinear.empty : PiecewiseLinear ∅ P f :=
  .congr .zero (fun _ hx => hx.elim)

/-- The rational vector space of piecewise linear expressions. -/
def PiecewiseLinear.submodule (s : Set X) (P : Set (X → ValueField)) :
    Submodule ℚ (X → ValueField) where
  carrier := {f | PiecewiseLinear s P f}
  add_mem' := PiecewiseLinear.add
  zero_mem' := PiecewiseLinear.zero
  smul_mem' q _ hf := PiecewiseLinear.smul hf q

theorem PiecewiseLinear.of_mem_span (hf : f ∈ Submodule.span ℚ P) : PiecewiseLinear s P f :=
  have h : Submodule.span ℚ P ≤ PiecewiseLinear.submodule s P :=
    Submodule.span_le.mpr fun _ hp => PiecewiseLinear.param hp
  h hf

theorem PiecewiseLinear.eval_mem (hf : PiecewiseLinear s P f) {x : X} (hx : x ∈ s)
    {M : Submodule ℚ ValueField}
    (hp : ∀ p ∈ P, p x ∈ M) : f x ∈ M := by
  induction hf with
  | zero => exact M.zero_mem
  | param h => exact hp _ h
  | add _ _ ih ih' => exact M.add_mem ih ih'
  | @max f g _ _ ih ih' =>
    rcases le_total (f x) (g x) with h | h
    · simpa only [max_eq_right h] using ih'
    · simpa only [max_eq_left h] using ih
  | smul _ q ih => exact M.smul_mem q ih
  | congr _ eq ih => exact eq hx ▸ ih

theorem PiecewiseLinear.mem_span_eval (hf : PiecewiseLinear s P f) {x : X} (hx : x ∈ s) :
    f x ∈ Submodule.span ℚ ((fun g => g x) '' P) :=
  hf.eval_mem hx (fun _ hp => Submodule.subset_span ⟨_, hp, rfl⟩)

/-! ### Finite sums and maxima -/

theorem PiecewiseLinear.sum {F : ι → X → ValueField} {a : Finset ι}
    (h : ∀ i ∈ a, PiecewiseLinear s P (F i)) : PiecewiseLinear s P (fun x => ∑ i ∈ a, F i x) := by
  induction a using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using (PiecewiseLinear.zero (s := s) (P := P))
  | cons i a _ ih =>
    simp only [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem PiecewiseLinear.sup' {F : ι → X → ValueField} {a : Finset ι} (ha : a.Nonempty)
    (h : ∀ i ∈ a, PiecewiseLinear s P (F i)) : PiecewiseLinear s P (fun x => a.sup' ha (fun i => F i x)) := by
  induction ha using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sup'_singleton] using h i (Finset.mem_singleton_self _)
  | cons i a _ ha ih =>
    simp only [Finset.forall_mem_cons] at h
    simpa only [Finset.sup'_cons ha] using h.1.max (ih h.2)

theorem PiecewiseLinear.inf' {F : ι → X → ValueField} {a : Finset ι} (ha : a.Nonempty)
    (h : ∀ i ∈ a, PiecewiseLinear s P (F i)) : PiecewiseLinear s P (fun x => a.inf' ha (fun i => F i x)) := by
  induction ha using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.inf'_singleton] using h i (Finset.mem_singleton_self _)
  | cons i a _ ha ih =>
    simp only [Finset.forall_mem_cons] at h
    simpa only [Finset.inf'_cons ha] using h.1.min (ih h.2)

/-- A finite pointwise maximum is PiecewiseLinear. State the maximum criterion by inequalities;
this also works for the empty family on the empty set. -/
theorem PiecewiseLinear.of_maximum_mem {F : ι → X → ValueField} {a : Set ι} (ha : a.Finite)
    (h : ∀ i ∈ a, PiecewiseLinear s P (F i)) (le : ∀ i ∈ a, ∀ x ∈ s, F i x ≤ f x)
    (att : ∀ x ∈ s, ∃ i ∈ a, f x ≤ F i x) : PiecewiseLinear s P f := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact PiecewiseLinear.empty
  obtain ⟨i, hi, -⟩ := att x hx
  refine (PiecewiseLinear.sup' (ha.toFinset_nonempty.mpr ⟨i, hi⟩)
    (fun i hi => h i (ha.mem_toFinset.mp hi))).congr ?_
  intro y hy
  exact le_antisymm
    (Finset.sup'_le _ _ (fun j hj => le j (ha.mem_toFinset.mp hj) y hy))
    (by
      obtain ⟨j, hj, hy'⟩ := att y hy
      exact hy'.trans (Finset.le_sup' (fun j => F j y) (ha.mem_toFinset.mpr hj)))

theorem PiecewiseLinear.of_maximum [Finite ι] {F : ι → X → ValueField}
    (h : ∀ i, PiecewiseLinear s P (F i)) (le : ∀ i, ∀ x ∈ s, F i x ≤ f x)
    (att : ∀ x ∈ s, ∃ i, f x ≤ F i x) : PiecewiseLinear s P f :=
  .of_maximum_mem (finite_univ (α := ι)) (fun i _ => h i) (fun i _ => le i)
    (fun x hx => (att x hx).imp (fun _ h => ⟨trivial, h⟩))

/-! ### Change of base -/

/-- Substitute piecewise linear formulas for all parameters, including changing the domain. -/
theorem PiecewiseLinear.pullback (hf : PiecewiseLinear s P f) {Y : Type*} {t : Set Y}
    {P' : Set (Y → ValueField)}
    {r : Y → X} (hr : MapsTo r t s) (hp : ∀ p ∈ P, PiecewiseLinear t P' (fun y => p (r y))) :
    PiecewiseLinear t P' (fun y => f (r y)) := by
  induction hf with
  | zero => exact PiecewiseLinear.zero
  | param h => exact hp _ h
  | add _ _ ih ih' => exact ih.add ih'
  | max _ _ ih ih' => exact ih.max ih'
  | smul _ q ih => exact ih.smul q
  | congr _ eq ih => exact ih.congr (fun _ hy => eq (hr hy))

theorem PiecewiseLinear.rebase (hf : PiecewiseLinear s P f) (hp : ∀ p ∈ P, PiecewiseLinear s P' p) :
    PiecewiseLinear s P' f :=
  hf.pullback (r := id) (fun _ => id) hp

theorem PiecewiseLinear.mono (hf : PiecewiseLinear s P f) (ht : t ⊆ s) : PiecewiseLinear t P f :=
  hf.pullback (r := id) ht (fun _ hp => PiecewiseLinear.param hp)

theorem PiecewiseLinear.mono_params (hf : PiecewiseLinear s P f) (hp : P ⊆ P') :
    PiecewiseLinear s P' f :=
  hf.rebase fun _ h => PiecewiseLinear.param (hp h)

/-- A piecewise linear formula extends to any larger domain. -/
theorem PiecewiseLinear.extend (hf : PiecewiseLinear s P f) (t : Set X) :
    ∃ g, PiecewiseLinear t P g ∧ EqOn g f s := by
  induction hf with
  | zero => exact ⟨_, PiecewiseLinear.zero, fun _ _ => rfl⟩
  | param h => exact ⟨_, PiecewiseLinear.param h, fun _ _ => rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨_, hf, ef⟩ := ih
    obtain ⟨_, hg, eg⟩ := ih'
    exact ⟨_, hf.add hg, fun _ hx => congrArg₂ _ (ef hx) (eg hx)⟩
  | max _ _ ih ih' =>
    obtain ⟨_, hf, ef⟩ := ih
    obtain ⟨_, hg, eg⟩ := ih'
    exact ⟨_, hf.max hg, fun _ hx => congrArg₂ _ (ef hx) (eg hx)⟩
  | smul _ q ih =>
    obtain ⟨_, hf, ef⟩ := ih
    exact ⟨_, hf.smul q, fun _ hx => congrArg _ (ef hx)⟩
  | congr _ eq ih =>
    obtain ⟨_, hf, ef⟩ := ih
    exact ⟨_, hf, ef.trans eq⟩

theorem PiecewiseLinear.extend_univ (hf : PiecewiseLinear s P f) :
    ∃ g, PiecewiseLinear univ P g ∧ EqOn g f s :=
  hf.extend _

/-! ### Finite dependence -/

theorem PiecewiseLinear.of_directed (hf : PiecewiseLinear s P f)
    {J : ι → Set (X → ValueField)} [Nonempty ι] (hJ : Directed (· ⊆ ·) J)
    (hp : ∀ p ∈ P, ∃ i, PiecewiseLinear s (J i) p) : ∃ i, PiecewiseLinear s (J i) f := by
  induction hf with
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, .zero⟩
  | param h => exact hp _ h
  | add _ _ ih ih' =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := ih'
    obtain ⟨k, ik, jk⟩ := hJ i j
    exact ⟨k, (hi.mono_params ik).add (hj.mono_params jk)⟩
  | max _ _ ih ih' =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := ih'
    obtain ⟨k, ik, jk⟩ := hJ i j
    exact ⟨k, (hi.mono_params ik).max (hj.mono_params jk)⟩
  | smul _ q ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, hi.smul q⟩
  | congr _ eq ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, hi.congr eq⟩

theorem PiecewiseLinear.finite_of_directed
    {J : ι → Set (X → ValueField)} [Nonempty ι] (hJ : Directed (· ⊆ ·) J)
    (hp : ∀ p ∈ P, ∃ i, PiecewiseLinear s (J i) p) {A : Set (X → ValueField)} (hA : A.Finite)
    (h : ∀ f ∈ A, PiecewiseLinear s P f) : ∃ i, ∀ f ∈ A, PiecewiseLinear s (J i) f := by
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, fun _ hx => hx.elim⟩
  | insert _ _ ih =>
    obtain ⟨hf, h⟩ := Set.forall_mem_insert.mp h
    obtain ⟨i, hi⟩ := hf.of_directed hJ hp
    obtain ⟨j, hj⟩ := ih h
    obtain ⟨k, ik, jk⟩ := hJ i j
    exact ⟨k, Set.forall_mem_insert.mpr
      ⟨hi.mono_params ik, fun f hf => (hj f hf).mono_params jk⟩⟩

/-- From a distinguished family of parameters used to express the functions
in a finite set, only finitely many parameters are needed. -/
theorem PiecewiseLinear.finiteDepend {A : Set (X → ValueField)} (hA : A.Finite)
    {B : Set ι} {z : ι → X → ValueField}
    (h : ∀ f ∈ A, PiecewiseLinear s (P ∪ z '' B) f) :
    ∃ B' ⊆ B, B'.Finite ∧ ∀ f ∈ A, PiecewiseLinear s (P ∪ z '' B') f := by
  let I := {b : Set ι // b ⊆ B ∧ b.Finite}
  let i₀ : I := ⟨∅, empty_subset _, finite_empty⟩
  have : Nonempty I := ⟨i₀⟩
  let J := fun i : I => P ∪ z '' i.val
  have hJ : Directed (· ⊆ ·) J :=
    fun i j => ⟨⟨_, union_subset i.2.1 j.2.1, i.2.2.union j.2.2⟩,
      union_subset_union_right P (image_mono subset_union_left),
      union_subset_union_right P (image_mono subset_union_right)⟩
  have hp : ∀ p ∈ P ∪ z '' B, ∃ i, PiecewiseLinear s (J i) p := by
    rintro _ (hp | ⟨b, hb, rfl⟩)
    · exact ⟨i₀, PiecewiseLinear.param (Or.inl hp)⟩
    · exact ⟨⟨{b}, singleton_subset_iff.mpr hb, finite_singleton b⟩,
        PiecewiseLinear.param (Or.inr ⟨b, rfl, rfl⟩)⟩
  obtain ⟨i, hi⟩ := PiecewiseLinear.finite_of_directed hJ hp hA h
  exact ⟨_, i.2.1, i.2.2, hi⟩

theorem PiecewiseLinear.finiteDepend_range {A : Set (X → ValueField)} (hA : A.Finite)
    {z : ι → X → ValueField}
    (h : ∀ f ∈ A, PiecewiseLinear s (P ∪ range z) f) :
    ∃ B : Set ι, B.Finite ∧ ∀ f ∈ A, PiecewiseLinear s (P ∪ z '' B) f := by
  rw [← image_univ] at h
  obtain ⟨B, -, hB⟩ := PiecewiseLinear.finiteDepend hA h
  exact ⟨B, hB⟩

theorem PiecewiseLinear.finite_params (hf : PiecewiseLinear s P f) :
    ∃ P' ⊆ P, P'.Finite ∧ PiecewiseLinear s P' f := by
  have h : ∀ g ∈ ({f} : Set _), PiecewiseLinear s (∅ ∪ id '' P) g := by
    simpa only [mem_singleton_iff, forall_eq, image_id, empty_union] using hf
  simpa only [mem_singleton_iff, forall_eq, image_id, empty_union]
    using PiecewiseLinear.finiteDepend (finite_singleton f) h

/-! ### Estimates -/

/-- A Lipschitz estimate relative to changes in all parameters. -/
theorem PiecewiseLinear.lipschitz (hf : PiecewiseLinear s P f) :
    ∃ C : ℚ, 0 < C ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ r : ValueField, 0 ≤ r →
      (∀ p ∈ P, |p x - p y| ≤ r) → |f x - f y| ≤ C * r := by
  suffices ∃ C : ℚ, ∀ x ∈ s, ∀ y ∈ s, ∀ r : ValueField, 0 ≤ r →
      (∀ p ∈ P, |p x - p y| ≤ r) → |f x - f y| ≤ C * r by
    obtain ⟨C, h⟩ := this
    refine ⟨C ⊔ 1, lt_of_lt_of_le zero_lt_one le_sup_right, fun x hx y hy r hr hp => ?_⟩
    exact (h x hx y hy r hr hp).trans (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr le_sup_left) hr)
  induction hf with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ => by simp⟩
  | param h =>
    exact ⟨1, fun _ _ _ _ _ _ hp => by simpa only [Rat.cast_one, one_mul] using hp _ h⟩
  | add _ _ ih ih' =>
    obtain ⟨C, h⟩ := ih
    obtain ⟨D, h'⟩ := ih'
    refine ⟨C + D, fun x hx y hy r hr hp => ?_⟩
    rw [add_sub_add_comm, Rat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h x hx y hy r hr hp) (h' x hx y hy r hr hp))
  | max _ _ ih ih' =>
    obtain ⟨C, h⟩ := ih
    obtain ⟨D, h'⟩ := ih'
    refine ⟨C ⊔ D, fun x hx y hy r hr hp => (abs_max_sub_max_le_max _ _ _ _).trans ?_⟩
    exact max_le
      ((h x hx y hy r hr hp).trans (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr le_sup_left) hr))
      ((h' x hx y hy r hr hp).trans (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr le_sup_right) hr))
  | smul _ q ih =>
    obtain ⟨C, h⟩ := ih
    refine ⟨|q| * C, fun x hx y hy r hr hp => ?_⟩
    rw [← smul_sub, Rat.smul_def, abs_mul, Rat.cast_mul, Rat.cast_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x hx y hy r hr hp) (abs_nonneg _)
  | congr _ eq ih =>
    obtain ⟨C, h⟩ := ih
    refine ⟨C, fun x hx y hy r hr hp => ?_⟩
    rw [← eq hx, ← eq hy]
    exact h x hx y hy r hr hp

end OAI.AlgebraicGeometry.Resolution.Simultaneous

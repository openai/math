module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Indicator

/-!
# Finite laws

Finitely supported probability distributions with real-valued masses
and real-valued expectations, without measurability issues. Same data
as `Convexity.StdSimplex ℝ α`, but a probability-oriented API and
minimal imports.

Further operations (`map`, `prod`, `unif`, ...) in `FinLaw.Map`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A finitely supported probability law. -/
structure FinLaw (α : Type*) where
  /-- Atom masses; usually accessed via coercion. -/
  mass : α → ℝ
  /-- Finset of atoms with positive mass. -/
  support : Finset α
  nonneg (x) : 0 ≤ mass x
  sum_one : ∑ x ∈ support, mass x = 1
  mem_support {x} : x ∈ support ↔ 0 < mass x

namespace FinLaw

variable {α β : Type*}

instance : CoeFun (FinLaw α) (fun _ => α → ℝ) := ⟨mass⟩
attribute [coe] mass

@[ext] lemma ext {p q : FinLaw α} (h : ∀ x, p x = q x) : p = q := by
  have hs : p.support = q.support := Finset.ext fun x => by rw [mem_support, mem_support, h]
  have hm := funext h
  cases p; cases q; cases hm; cases hs; rfl

variable (p : FinLaw α)

lemma pos {x} (h : x ∈ p.support) : 0 < p x := p.mem_support.mp h

lemma notMem_support {x} : x ∉ p.support ↔ p x = 0 := by
  rw [mem_support, not_lt, (p.nonneg x).ge_iff_eq, eq_comm]

lemma eq_zero {x} (h : x ∉ p.support) : p x = 0 := p.notMem_support.mp h

lemma sum_one_of_subset {s : Finset α} (hs : p.support ⊆ s) : ∑ x ∈ s, p x = 1 :=
  (Finset.sum_subset hs (fun _ _ hx => p.eq_zero hx)).symm.trans p.sum_one

lemma sum_one_univ [Fintype α] : ∑ x, p x = 1 :=
  p.sum_one_of_subset (Finset.subset_univ _)

lemma support_nonempty : p.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have := p.sum_one
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

lemma nonempty (p : FinLaw α) : Nonempty α := p.support_nonempty.to_type

lemma le_one (x) : p x ≤ 1 := by
  by_cases h : x ∈ p.support
  · rw [← p.sum_one]
    exact Finset.single_le_sum (fun y _ => p.nonneg y) h
  · rw [p.eq_zero h]
    exact zero_le_one

open scoped Classical in
/-- Constructor given a finset supporting the mass. -/
def ofSupport (m : α → ℝ) (s : Finset α) (h₀ : ∀ x, 0 ≤ m x)
    (h₁ : ∑ x ∈ s, m x = 1) (h : ∀ x ∉ s, m x = 0) : FinLaw α where
  mass := m
  support := s.filter fun x => m x ≠ 0
  nonneg := h₀
  sum_one := (Finset.sum_subset (Finset.filter_subset ..) fun x hx h' =>
    by_contra fun hn => h' (Finset.mem_filter.mpr ⟨hx, hn⟩)).trans h₁
  mem_support {x} := by
    rw [Finset.mem_filter]
    exact ⟨fun hx => (h₀ x).lt_of_ne hx.2.symm,
      fun hx => ⟨Classical.byContradiction fun hn => hx.ne' (h x hn), hx.ne'⟩⟩

@[simp] lemma ofSupport_apply (m : α → ℝ) (s h₀ h₁ h x) : ofSupport m s h₀ h₁ h x = m x := rfl

/-- Constructor on a finite type. -/
def ofFintype [Fintype α] (m : α → ℝ) (h₀ : ∀ x, 0 ≤ m x)
    (h₁ : ∑ x, m x = 1) : FinLaw α :=
  ofSupport m Finset.univ h₀ h₁ (fun _ hx => False.elim (hx (Finset.mem_univ _)))

@[simp] lemma ofFintype_apply [Fintype α] (m : α → ℝ) (h₀ h₁ x) :
    ofFintype m h₀ h₁ x = m x := rfl

/-- Expectation of a real function. -/
def expect (f : α → ℝ) : ℝ := ∑ x ∈ p.support, p x * f x

lemma expect_def (f) : p.expect f = ∑ x ∈ p.support, p x * f x := rfl

lemma expect_of_subset {s : Finset α} (hs : p.support ⊆ s) (f) :
    p.expect f = ∑ x ∈ s, p x * f x :=
  Finset.sum_subset hs fun x _ hx => by rw [p.eq_zero hx, zero_mul]

lemma expect_univ [Fintype α] (f) : p.expect f = ∑ x, p x * f x :=
  p.expect_of_subset (Finset.subset_univ _) f

lemma expect_congr {f g} (h : ∀ x ∈ p.support, f x = g x) : p.expect f = p.expect g :=
  Finset.sum_congr rfl fun x hx => by rw [h x hx]

lemma expect_mono {f g} (h : ∀ x ∈ p.support, f x ≤ g x) : p.expect f ≤ p.expect g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (p.nonneg x)

@[simp] lemma expect_const (c) : p.expect (fun _ => c) = c := by
  rw [expect_def, ← Finset.sum_mul, p.sum_one, one_mul]

lemma expect_le {f c} (h : ∀ x ∈ p.support, f x ≤ c) : p.expect f ≤ c :=
  (p.expect_mono h).trans_eq (p.expect_const c)

lemma le_expect {f c} (h : ∀ x ∈ p.support, c ≤ f x) : c ≤ p.expect f :=
  (p.expect_const c).ge.trans (p.expect_mono h)

lemma expect_nonneg {f} (h : ∀ x ∈ p.support, 0 ≤ f x) : 0 ≤ p.expect f :=
  p.le_expect h

lemma expect_add (f g) :
    p.expect (fun x => f x + g x) = p.expect f + p.expect g := by
  simp only [expect_def, mul_add, Finset.sum_add_distrib]

lemma expect_sub (f g) :
    p.expect (fun x => f x - g x) = p.expect f - p.expect g := by
  simp only [expect_def, mul_sub, Finset.sum_sub_distrib]

lemma expect_neg (f) :
    p.expect (fun x => - f x) = - p.expect f := by
  simp only [expect_def, mul_neg, Finset.sum_neg_distrib]

lemma expect_mul_const (f) (c : ℝ) :
    p.expect (fun x => f x * c) = p.expect f * c := by
  simp only [expect_def, ← mul_assoc, Finset.sum_mul]

lemma expect_const_mul (c : ℝ) (f) :
    p.expect (fun x => c * f x) = c * p.expect f := by
  simp only [mul_comm c, expect_mul_const]

lemma expect_sum (s : Finset β) (f : β → α → ℝ) :
    p.expect (fun x => ∑ y ∈ s, f y x) = ∑ y ∈ s, p.expect (f y) := by
  simp only [expect_def, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma expect_comm (q : FinLaw β) (f : α → β → ℝ) :
    p.expect (fun x => q.expect (f x)) = q.expect (fun y => p.expect (fun x => f x y)) := by
  rw [expect_def q] -- outer RHS
  simp only [expect_def q, expect_sum, expect_const_mul]

/-- Probability of an event. -/
def prob (s : Set α) : ℝ := p.expect (s.indicator (fun _ => 1))

lemma prob_def (s) : p.prob s = p.expect (s.indicator (fun _ => 1)) := rfl

lemma prob_eq_expect (s : Set α) [DecidablePred (· ∈ s)] :
    p.prob s = p.expect (fun x => if x ∈ s then 1 else 0) :=
  p.expect_congr fun _ _ => Set.indicator_apply ..

lemma prob_nonneg (s) : 0 ≤ p.prob s := by
  classical
  rw [prob_eq_expect]
  exact p.expect_nonneg fun _ _ => by split <;> simp

lemma prob_le_one (s) : p.prob s ≤ 1 := by
  classical
  rw [prob_eq_expect]
  exact p.expect_le fun _ _ => by split <;> simp

@[simp] lemma prob_empty : p.prob ∅ = 0 := by
  classical
  simp [prob_eq_expect]

@[simp] lemma prob_univ : p.prob Set.univ = 1 := by
  classical
  simp [prob_eq_expect]

lemma prob_eq_sum (s : Set α) [DecidablePred (· ∈ s)] :
    p.prob s = ∑ x ∈ p.support with x ∈ s, p x := by
  simp only [prob_eq_expect, expect_def, mul_ite, mul_one, mul_zero, Finset.sum_filter]

lemma prob_finset (s : Finset α) : p.prob ↑s = ∑ x ∈ s, p x := by
  classical
  rw [prob_eq_sum]
  refine Finset.sum_subset (fun _ hx => (Finset.mem_filter.mp hx).2) fun x hx hn => ?_
  exact p.eq_zero (fun hm => hn (Finset.mem_filter.mpr ⟨hm, hx⟩))

@[simp] lemma prob_singleton (x) : p.prob {x} = p x := by
  rw [← Finset.coe_singleton, prob_finset, Finset.sum_singleton]

lemma prob_pos_iff (s : Set α) : 0 < p.prob s ↔ ∃ x ∈ p.support, x ∈ s := by
  classical
  rw [prob_eq_sum, Finset.sum_pos_iff_of_nonneg (fun x _ => p.nonneg x)]
  simp only [Finset.mem_filter, ← p.mem_support]
  exact exists_congr fun _ => by tauto

lemma ext_prob {p q : FinLaw α} (h : ∀ s, p.prob s = q.prob s) : p = q :=
  ext fun x => by rw [← prob_singleton, ← prob_singleton q, h]

lemma ext_expect {p q : FinLaw α} (h : ∀ f, p.expect f = q.expect f) : p = q :=
  ext_prob fun _ => h _

lemma expect_pos_iff {f} (h : ∀ x ∈ p.support, 0 ≤ f x) :
    0 < p.expect f ↔ ∃ x ∈ p.support, 0 < f x := by
  rw [expect_def, Finset.sum_pos_iff_of_nonneg (fun x hx => mul_nonneg (p.nonneg x) (h x hx))]
  exact exists_congr fun _ => and_congr_right fun hx => mul_pos_iff_of_pos_left (p.pos hx)

end FinLaw
end OAI.NumberTheory.Langlands

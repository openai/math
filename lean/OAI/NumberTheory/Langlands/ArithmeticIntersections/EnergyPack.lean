module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Packing inequality from finite-set subadditivity with cross terms
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped ENNReal


variable {ι : Type*} [DecidableEq ι] (E : Finset ι → ℝ≥0∞) (c : ι → ℝ)
  {cross : ι → ι → ℝ}
  (symm : ∀ i j, cross i j = cross j i)
  (hzero : E ∅ = 0)
  (hcost : ∀ i, (E {i} : EReal) ≤ c i)
  (hadd : ∀ (s : Finset ι) (i), i ∉ s →
    (E (insert i s) : EReal) ≤ E {i} + (E s : EReal) + ((∑ j ∈ s, cross i j : ℝ) : EReal))

include symm hzero hcost hadd

/-- Subadditive energy bound. The diagonal entries cancel. -/
lemma energy_finset_bound (s : Finset ι) :
    (E s : EReal) ≤
      (((∑ i ∈ s, ∑ j ∈ s, cross i j) + ∑ i ∈ s, (2 * c i - cross i i)) / (2 : ℝ) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | @insert i s hi ih =>
    refine (hadd s i hi).trans ((add_le_add (add_le_add (hcost i) ih) le_rfl).trans ?_)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have : ∑ j ∈ s, cross j i = ∑ j ∈ s, cross i j := Finset.sum_congr rfl fun j _ => symm j i
    simp only [Finset.sum_insert hi, Finset.sum_add_distrib, this]
    exact le_of_eq (by ring)


lemma energy_pack (s : Finset ι) :
    - (∑ i ∈ s, (2 * c i - cross i i)) ≤ ∑ i ∈ s, ∑ j ∈ s, cross i j := by
  have h := energy_finset_bound E c symm hzero hcost hadd s
  have h' := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans h)
  rw [le_div_iff₀ zero_lt_two, zero_mul] at h'
  exact neg_le_iff_add_nonneg.mpr h'

end OAI.NumberTheory.Langlands.ArithmeticIntersections

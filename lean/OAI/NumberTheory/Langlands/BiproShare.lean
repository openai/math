module

public import OAI.NumberTheory.Langlands.Length.LengthBipro

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

public section
namespace OAI.NumberTheory.Langlands.bipro

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {I : Type*}

section

variable [Finite I]

/-- Relative length of one summand. -/
@[expose] noncomputable def share (X : I → C) (i : I) : ℝ :=
  len C (X i) / len C (bipro X)

lemma share_nonneg (X : I → C) (i : I) : 0 ≤ share X i :=
  div_nonneg ((len C).nonneg _) ((len C).nonneg _)

lemma len_le_total (X : I → C) (i : I) : len C (X i) ≤ len C (bipro X) := by
  let := Fintype.ofFinite I
  rw [Length.apply_bipro]
  exact Finset.single_le_sum (f := fun i => len C (X i)) (fun _ _ => (len C).nonneg _)
    (Finset.mem_univ _)

lemma len_mul_share (X : I → C) (i : I) :
    len C (bipro X) * share X i = len C (X i) := by
  rcases ((len C).nonneg (bipro X)).eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact le_antisymm ((len C).nonneg _) ((len_le_total X i).trans h.ge)
  · exact mul_div_cancel₀ _ (ne_of_gt h)

end

variable [Fintype I] {X : I → C}

lemma sum_share (h : 0 < len C (bipro X)) :
    ∑ i, share X i = 1 := by
  unfold share
  rw [← Finset.sum_div, ← Length.apply_bipro, div_self h.ne']

end OAI.NumberTheory.Langlands.bipro

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi

/-!
# Error estimate when tensoring by a nearly flat bundle
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A : R.Bundle)

section
variable [R.Coherent]

theorem capacity_neg_le (w : ℝ) : R.capacity (-w) A.obj ≤ A.dAbs w := by
  rw [A.capacity_eq_dPlus, neg_neg]
  exact A.dPlus_le_dAbs w

theorem abs_chi_neg_le (w : ℝ) : |R.chi (-w) A.obj| ≤ A.dAbs w := by
  rw [chi, ← A.rank_eq_rk, neg_mul, ← sub_eq_add_neg]
  exact A.abs_le_dAbs w

theorem abs_chi_tensor_sub_le (w t : ℝ) (X : R.C) :
    |R.chi t (A.obj ⊗ₒ X) - R.rk A.obj * R.chi (t + w) X| ≤ A.dAbs w * R.rk X := by
  have ht := R.chi_tensor (-w) (t+w) A.obj X
  rw [← add_assoc (-w), neg_add_cancel_comm] at ht
  rw [ht, add_sub_cancel_right, abs_mul, abs_of_nonneg (R.rk_nonneg X)]
  exact mul_le_mul_of_nonneg_right (A.abs_chi_neg_le w) (R.rk_nonneg X)

end

theorem abs_capacity_tensor_sub_le [R.Compatible] [DeviationAPI] (w t : ℝ) (X : R.C) :
    |R.capacity t (A.obj ⊗ₒ X) - R.rk A.obj * R.capacity (t + w) X| ≤ A.dAbs w * R.rk X := by
  have hl := R.capacity_tensor_ge (-w) (t+w) A.obj X
  have hr := R.capacity_tensor_le (-w) (t+w) A.obj X
  rw [← add_assoc (-w), neg_add_cancel_comm] at hl hr
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_iff_le_add.mpr hr).trans
      (mul_le_mul_of_nonneg_right (A.capacity_neg_le w) (R.rk_nonneg X))
  · exact (sub_le_iff_le_add'.mpr hl).trans
      (mul_le_mul_of_nonneg_right
        (max_le ((neg_le_abs _).trans (A.abs_chi_neg_le w)) (A.dAbs_nonneg w))
        (R.rk_nonneg X))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

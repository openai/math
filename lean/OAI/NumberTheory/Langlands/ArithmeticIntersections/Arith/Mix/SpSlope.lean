module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality

/-!
# Trace estimates for the mixed gap lower bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix

open scoped Ac

variable {R : Arith} {v : R.Place}
variable [SlopeTensor R] (e : v.Eval)

open Filter Topology MeasureTheory

theorem avg_trace_anti (X : R.C) {t T} (ht : 0 < t) (hle : t ≤ T) :
    e.trace X T / T ≤ e.trace X t / t := by
  rw [div_le_div_iff₀ (ht.trans_le hle) ht]
  linarith only [mul_le_mul_of_nonneg_right (e.trace_sub_bounds X ht.le hle).2 ht.le,
    mul_le_mul_of_nonneg_right (e.trace_bounds X ht.le).1 (sub_nonneg.mpr hle)]

/-- If Q has constant slope until D, tensor evaluation is pure scaling on shorter
objects. -/
theorem len_tensor_exact {Q W : R.C} {t D c}
    (hp : ∀ s, 0 < s → s ≤ D → e.trace Q s = c * s)
    (hw : v.Killed t W) (hlt : t < D) :
    e.len (Q ⊗ₒ W) = c * e.len W := by
  have hD : 0 < D := hw.1.trans_lt hlt
  have h₀ : e.slope Q 0 = c := by
    apply tendsto_nhds_unique (e.tendsto_trace_div Q)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hD)]
      with s (hs : 0 < s) hsD
    exact ((div_eq_iff hs.ne').mpr (hp _ hs hsD)).symm
  have h₁ := e.slope_eq_of_trace h₀.le (hp _ hD le_rfl) hw.1 hlt
  rw [← e.trace_eq_len (hw.tensor_left Q), ← e.trace_eq_len hw]
  apply le_antisymm
  · rw [← h₀]
    exact e.trace_le_slope_mul ..
  · rw [← h₁]
    exact e.slope_mul_trace_le ..

/-- Tensor evaluated length estimate by truncation at d. -/
theorem len_tensor_bound (Q : R.C) {W : R.C} {d D} (hw : v.Killed D W)
    (hd : 0 < d) (hle : d ≤ D) :
    e.len (Q ⊗ₒ W) ≤ (e.trace Q d / d) * e.len W + e.slope Q 0 * e.trace W d := by
  have h : e.trace (Q ⊗ₒ W) D - e.trace (Q ⊗ₒ W) d ≤
      (e.trace Q d / d) * (e.trace W D - e.trace W d) := by
    rw [← e.intervalIntegral_slope _ hd.le hw.1,
      ← e.intervalIntegral_slope _ hd.le hw.1, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hle (e.slope_anti _).intervalIntegrable
      ((e.slope_anti _).intervalIntegrable.const_mul _)
    intro u hu
    rw [e.slope_tensor]
    exact mul_le_mul_of_nonneg_right ((e.slope_anti Q hu.1).trans
      ((le_div_iff₀ hd).mpr (e.trace_bounds Q hd.le).1)) (e.slope_nonneg ..)
  rw [e.trace_eq_len (hw.tensor_left Q), e.trace_eq_len hw] at h
  linarith only [h, e.trace_le_slope_mul Q W d,
    mul_nonneg (div_nonneg (e.trace_nonneg Q d) hd.le) (e.trace_nonneg W d)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix

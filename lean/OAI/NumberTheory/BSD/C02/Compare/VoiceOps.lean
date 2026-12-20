module

public import OAI.NumberTheory.BSD.C02.Compare.Voice
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open MeasureTheory

variable (μ ν : Measure ℝ) (J r : ℝ)

theorem exp_div_dilate :
    (∫ z, Real.exp (z / J) ∂μ.map (r * ·)) =
      ∫ z, Real.exp (z / (J / r)) ∂μ := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp [div_div_eq_mul_div, mul_comm r]

theorem voice_dilate (hr : 0 < r) :
    voice (μ.map (r * ·)) J = r * voice μ (J/r) := by
  rw [voice, exp_div_dilate, voice, ← mul_assoc, mul_div_cancel₀ _ hr.ne']

theorem exp_div_conv [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (∫ z, Real.exp (z / J) ∂μ.conv ν) =
      (∫ z, Real.exp (z / J) ∂μ) * ∫ z, Real.exp (z / J) ∂ν := by
  rw [Measure.conv, integral_map (by fun_prop) (by fun_prop), ← integral_prod_mul]
  simp [add_div, Real.exp_add]

theorem voice_conv [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : 0 < ∫ z, Real.exp (z / J) ∂μ) (hν : 0 < ∫ z, Real.exp (z / J) ∂ν) :
    voice (μ.conv ν) J = voice μ J + voice ν J := by
  rw [voice, exp_div_conv, Real.log_mul hμ.ne' hν.ne', mul_add, voice, voice]

end OAI.NumberTheory.BSD.C02

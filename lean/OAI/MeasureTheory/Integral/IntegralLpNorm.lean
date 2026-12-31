module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Integral bounds without a measurability hypothesis

A pointwise envelope can bound the integral of the norm of an arbitrary
function. The envelope alone cannot imply measurability. This module
preserves the integral and essential-supremum convention used in the
original estimates. For a.e. strongly measurable functions the bound gives
the same bound on Mathlib's `eLpNorm`.
-/

namespace OAI.MeasureTheory

public section
noncomputable section

open _root_.MeasureTheory
open scoped ENNReal

namespace Integral

section
variable {α E F : Type*} [MeasurableSpace α]
variable {μ : Measure α} {f : α → E} {g : α → F} {p : ℝ≥0∞}

section
variable [ENorm E]

/-- The integral formula for the extended norm, also on nonmeasurable functions.
At exponent infinity it uses the essential supremum. -/
def integralLpNorm (f : α → E) (p : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  if p = 0 then 0 else if p = ∞ then eLpNormEssSup f μ else eLpNorm' f p.toReal μ

theorem integralLpNorm_top :
    integralLpNorm f ∞ μ = eLpNormEssSup f μ := by
  simp [integralLpNorm]

theorem integralLpNorm_one :
    integralLpNorm f 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  simp [integralLpNorm, eLpNorm']

theorem integralLpNorm_finite (hp : p ≠ 0) (ht : p ≠ ∞) :
    integralLpNorm f p μ = eLpNorm' f p.toReal μ := by
  simp [integralLpNorm, hp, ht]

theorem integralLpNorm_eq [TopologicalSpace E] (hf : AEStronglyMeasurable f μ) :
    integralLpNorm f p μ = eLpNorm f p μ := by
  simp [integralLpNorm, eLpNorm, hf]

end

variable [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Bound by a measurable majorant, keeping the bounded function arbitrary. -/
theorem integralLpNorm_le (hg : AEStronglyMeasurable g μ) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    integralLpNorm f p μ ≤ eLpNorm g p μ := by
  rw [← integralLpNorm_eq hg]
  have he : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ :=
    Filter.Eventually.of_forall fun x => enorm_le_iff_norm_le.mpr (h x)
  unfold integralLpNorm
  split_ifs
  · exact le_rfl
  · exact eLpNormEssSup_mono_enorm_ae he
  · exact eLpNorm'_mono_enorm_ae ENNReal.toReal_nonneg he

end

/-- Elementary interpolation between `p` and `∞`. -/
theorem integralLpNorm_interpolate {α E : Type*} [MeasurableSpace α] [ENorm E] {μ : Measure α}
    {p q C : ℝ≥0∞} (hp : 0 < p) (hle : p ≤ q) {f : α → E}
    (h : integralLpNorm f p μ ≤ C) (ht : integralLpNorm f ⊤ μ ≤ C) :
    integralLpNorm f q μ ≤ C := by
  obtain rfl | hC := eq_or_ne C ⊤
  · exact le_top
  obtain rfl | hq := eq_or_ne q ⊤
  · exact ht
  have hp' := (hle.trans_lt (lt_top_iff_ne_top.mpr hq)).ne
  have hq' := hp.trans_le hle
  have hpr := ENNReal.toReal_pos hp.ne' hp'
  have hqr := ENNReal.toReal_pos hq'.ne' hq
  obtain ⟨r, hr, he⟩ := exists_nonneg_add_of_le (ENNReal.toReal_mono hq hle)
  rw [add_comm] at he
  rw [integralLpNorm_finite hp.ne' hp'] at h
  rw [integralLpNorm_top] at ht
  rw [integralLpNorm_finite hq'.ne' hq, ← ENNReal.rpow_le_rpow_iff hqr,
    ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hqr, ← he]
  simp_rw [ENNReal.rpow_add_of_nonneg _ _ hr hpr.le]
  calc
    _ ≤ ∫⁻ x, C ^ r * ‖f x‖ₑ ^ p.toReal ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hx.trans ht) hr) _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr hC),
        lintegral_rpow_enorm_eq_rpow_eLpNorm' hpr]
      gcongr

end Integral

end

end

end OAI.MeasureTheory

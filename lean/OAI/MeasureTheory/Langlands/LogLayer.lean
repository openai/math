module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Layer cake under logarithmic tail bounds -/

public section

namespace OAI.MeasureTheory.Langlands

open intervalIntegral _root_.MeasureTheory Real Set
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A bounded function whose positive level sets lie outside small balls of
radius proportional to the level. Under logarithmic tail growth, controls
the integral logarithmically in the slope-to-height ratio. -/
lemma log_layer {f : α → ℝ} {C L M : ℝ} (hM : 0 < M) (hL : M ≤ L) (hC : 0 ≤ C)
    (hm : AEMeasurable f μ) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ M)
    (ht : ∀ t ∈ Ioc 0 M, μ {x | t < f x} ≤ ENNReal.ofReal (C * log (2 / (t / L)))) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal (C * M * (log (2 * L / M) + 1)) := by
  have hLp := hM.trans_le hL
  rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hn) hm]
  let g t := C * (log (2 * L) - log t)
  have he (t : ℝ) (h : 0 < t) : C * log (2 / (t / L)) = g t := by
    rw [div_div_eq_mul_div, log_div (by positivity) h.ne']
  have hi : IntervalIntegrable log volume 0 M := intervalIntegrable_log'
  have hig : IntegrableOn g (Ioc 0 M) :=
    ((intervalIntegrable_const.sub hi).const_mul C).1
  have hp : 0 ≤ᵐ[volume.restrict (Ioc 0 M)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hC (sub_nonneg.mpr (Real.log_le_log ht.1 (by linarith [ht.2])))
  calc
    _ ≤ ∫⁻ t in Ioi 0, (Ioc 0 M).indicator (fun t => ENNReal.ofReal (g t)) t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (h : 0 < t)
      rcases le_or_gt t M with h'|h'
      · have htm : t ∈ Ioc 0 M := ⟨h,h'⟩
        rw [indicator_of_mem htm, ← he _ h]
        exact ht _ htm
      · rw [show {x | t < f x} = ∅ from eq_empty_iff_forall_notMem.mpr
          (fun x => ((hb x).trans h'.le).not_gt), measure_empty]
        exact zero_le
    _ = _ := by
      rw [setLIntegral_indicator measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self,
        ← ofReal_integral_eq_lintegral_ofReal hig hp,
        ← intervalIntegral.integral_of_le hM.le]
      congr 1
      unfold g
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const hi,
        integral_log, intervalIntegral.integral_const, smul_eq_mul,
        log_div (by positivity) hM.ne']
      ring

end OAI.MeasureTheory.Langlands

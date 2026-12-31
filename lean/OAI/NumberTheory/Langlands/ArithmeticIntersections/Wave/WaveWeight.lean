module
public import Mathlib.Analysis.Calculus.ContDiff.Defs

public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
public import OAI.Analysis.Langlands.FourierDefs
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.Analysis.Langlands.TransformMajorant
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.NumberTheory.Langlands.UnitProbe
import OAI.Analysis.Langlands.FourierBasic
import OAI.NumberTheory.Langlands.MeasureExt

/-!
# Uniqueness of a spectral measure
A representing measure automatically gets the unit interval bound from a known
representation by a FrequencyBound measure.
-/

public section
open MeasureTheory OAI.NumberTheory.Langlands.MeasureTheory Set
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open Analysis.Langlands

lemma weight_ext {μ ν : Measure ℝ} (hb : FrequencyBound μ)
    (h : ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      Integrable (angFT f) ν ∧ (∫ t, angFT f t ∂ν) = ∫ t, angFT f t ∂μ) :
    ν = μ := by
  have := hb.hasTemperateGrowth
  suffices ν.HasTemperateGrowth from
    Measure.ext_of_integral_angFT fun f hf hc => (h f hf hc).2
  obtain ⟨f, hf, hc, _, hp, hone⟩ := exists_angFT_bump zero_lt_one
  obtain ⟨C, hC, he⟩ := angFT_shift_log_bound hf hc hb
  refine HasUnitBound.hasTemperateGrowth_log ⟨C, hC, fun t => ?_⟩
  let g (x : ℝ) := Complex.exp (Complex.I * (-t : ℝ) * x) • f x
  have hg (s) : angFT g s = angFT f (s - t) := by
    simpa only [sub_eq_add_neg] using angFT_exp_smul f (-t) s
  have hgd : ContDiff ℝ ∞ g :=
    (show ContDiff ℝ ∞ (fun x : ℝ => Complex.exp (Complex.I * (-t : ℝ) * x))
      from (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).mul hf
  have hgc : HasCompactSupport g := by
    change HasCompactSupport ((fun x : ℝ => Complex.exp (Complex.I * (-t : ℝ) * x)) * f)
    exact hc.mul_left
  obtain ⟨hi, eq⟩ := h g hgd hgc

  have bound : (∫ s, RCLike.re (angFT g s) ∂ν) ≤ C * Real.log (2 + |t|) := by
    rw [integral_re hi, eq]
    simp_rw [hg]
    exact (Complex.re_le_norm _).trans (he t).2
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal bound)
  rw [ofReal_integral_eq_lintegral_ofReal hi.re (ae_of_all _ fun s => by
    change 0 ≤ (angFT g s).re
    rw [hg]; exact (hp _).1)]
  calc
    _ = ∫⁻ s, (Icc (t - 1) (t + 1)).indicator (fun _ => (1 : ENNReal)) s ∂ν := by
      simp [lintegral_indicator measurableSet_Icc]
    _ ≤ _ := by
      refine lintegral_mono fun s => ?_
      rw [indicator_apply]
      split
      · rename_i hs
        rw [hg, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hone _ (abs_le.mpr
          ⟨by linarith [hs.1], by linarith [hs.2]⟩))
      · exact zero_le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

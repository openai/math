module

public import OAI.Analysis.Langlands.FourierDefs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Absolutely convergent exponential series
-/

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.Explicit

/-- Exponential phase in our sign convention. -/
def phase (t x : ℝ) : ℂ := exp (I*t*x)

@[simp] lemma phase_zero (t : ℝ) : phase t 0 = 1 := by simp [phase]

lemma phase_add (t x y : ℝ) : phase t (x+y) = phase t x * phase t y := by
  simp [phase, mul_add, exp_add]

@[simp] lemma norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := by simp [phase, norm_exp]

@[fun_prop] lemma continuous_phase (t : ℝ) : Continuous (phase t) := by
  unfold phase
  fun_prop

def expSeries (c : ℝ → ℂ) (x : ℝ) : ℂ := ∑' t, phase t x * c t

namespace expSeries

variable {c : ℝ → ℂ} (hc : Summable c)
include hc

lemma summable (x : ℝ) : Summable (fun t ↦ phase t x * c t) :=
  hc.norm.of_norm_bounded (by simp)

lemma norm_le (x : ℝ) : ‖expSeries c x‖ ≤ ∑' t, ‖c t‖ :=
  (tsum_of_norm_bounded hc.norm.hasSum (by simp))

lemma tendsto_sub {α : Type*} {l : Filter α} {x y : α → ℝ}
    (h : ∀ t, c t ≠ 0 → Tendsto (fun i ↦ phase t (x i - y i)) l (𝓝 1)) :
    Tendsto (fun i ↦ expSeries c (x i) - expSeries c (y i)) l (𝓝 0) := by
  simp_rw [expSeries, ← (summable hc _).tsum_sub (summable hc _)]
  rw [show (0 : ℂ) = ∑' _ : ℝ, (0 : ℂ) by simp]
  apply tendsto_tsum_of_dominated_convergence (hc.norm.add hc.norm)
  · intro t
    by_cases ht : c t = 0
    · simpa [ht] using tendsto_const_nhds
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have e i : phase t (x i) * c t - phase t (y i) * c t =
        phase t (y i) * ((phase t (x i - y i) - 1) * c t) := by
      rw [← mul_assoc, mul_sub, ← phase_add, add_sub_cancel, mul_one, sub_mul]
    simp_rw [e, norm_mul, norm_phase, one_mul]
    simpa using ((h t ht).sub_const 1).norm.mul_const ‖c t‖
  · exact Eventually.of_forall fun i t ↦ (norm_sub_le ..).trans (by simp)

lemma uniformContinuous : UniformContinuous (expSeries c) := by
  rw [UniformContinuous, uniformity_eq_comap_nhds_zero ℂ, tendsto_comap_iff]
  refine tendsto_sub hc (fun t _ ↦ ?_)
  rw [uniformity_eq_comap_nhds_zero ℝ, ← phase_zero t]
  exact ((continuous_phase t).tendsto _).comp tendsto_comap

lemma integrable_mul {f : ℝ → ℂ} {μ : Measure ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ f x * expSeries c x) μ :=
  ((hf.norm.mul_const (∑' t, ‖c t‖))).mono'
    (hf.aestronglyMeasurable.mul (uniformContinuous hc).continuous.aestronglyMeasurable)
    (ae_of_all _ (fun x ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le hc x) (norm_nonneg _)))

lemma integral_mul {f : ℝ → ℂ} {μ : Measure ℝ} (hf : Integrable f μ) :
    ∫ x, f x * expSeries c x ∂μ =
      ∑' t, (∫ x, f x * phase t x ∂μ) * c t := by
  let s := Function.support c
  have : Countable s := hc.countable_support.to_subtype
  rw [← tsum_subtype_eq_of_support_subset (s := s) (Function.support_mul_subset_right ..)]
  have e x : f x * expSeries c x = ∑' t : s, f x * phase t x * c t := by
    rw [expSeries, ← tsum_subtype_eq_of_support_subset (s := s)
      (Function.support_mul_subset_right ..), ← tsum_mul_left]
    simp_rw [mul_assoc]
  simp_rw [e]
  rw [← integral_tsum_of_summable_integral_norm]
  · simp_rw [integral_mul_const]
  · intro t
    refine Integrable.mul_const (hf.mono
      (hf.aestronglyMeasurable.mul (continuous_phase _).aestronglyMeasurable) ?_) _
    exact ae_of_all _ (by simp)
  · simp only [norm_mul, norm_phase, mul_one, integral_mul_const]
    exact (hc.norm.subtype s).mul_left _

lemma integral_laplace {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ in Ioi 0, exp (-z*x) * expSeries c x =
      ∑' t, (1 / (z - I*t)) * c t := by
  rw [integral_mul hc (integrableOn_exp_mul_complex_Ioi (by simpa) 0).integrable]
  refine tsum_congr fun t ↦ ?_
  have ht : (-(z - I*t)).re < 0 := by simpa
  simp_rw [phase, ← exp_add, ← add_mul, show -z + I*t = -(z - I*t) by ring]
  rw [integral_exp_mul_complex_Ioi ht]
  rw [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]

lemma tendsto_abel (t : ℝ) :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ) *
      ∫ x : ℝ in Ioi 0, exp (-(σ + I*t)*x) * expSeries c x)
      (𝓝[>] 0) (𝓝 (c t)) := by
  have ht : Tendsto
      (fun σ : ℝ ↦ ∑' u, ((σ : ℂ) / (σ + I*t - I*u)) * c u)
      (𝓝[>] 0) (𝓝 (∑' u : ℝ, if u = t then c t else 0)) := by
    apply tendsto_tsum_of_dominated_convergence hc.norm
    · intro u
      split
      case isTrue h =>
        subst u
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
        simp [hσ.ne']
      case isFalse h =>
        have ne : I * (t : ℂ) ≠ I * u :=
          fun e ↦ h (ofReal_injective (mul_left_cancel₀ I_ne_zero e.symm))
        have ha : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := by
          simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using (ha.div ((ha.add_const (I*t)).sub_const (I*u))
          (by simpa using sub_ne_zero.mpr ne)).mul_const (c u)
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ) u
      have hle : σ ≤ ‖σ + I*t - I*u‖ := by simpa using re_le_norm (σ + I*t - I*u)
      rw [norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hσ]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hσ.trans_le hle)).mpr hle)
  simp only [tsum_ite_eq] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  rw [integral_laplace hc (by simpa), ← tsum_mul_left]
  simp [div_eq_mul_inv, mul_assoc]

lemma ext {d : ℝ → ℂ} (hd : Summable d) (h : expSeries c = expSeries d) : c = d := by
  funext t
  have ht := tendsto_abel hc t
  rw [h] at ht
  exact tendsto_nhds_unique ht (tendsto_abel hd t)

end expSeries

end OAI.NumberTheory.Langlands.Explicit

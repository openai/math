module

public import OAI.Analysis.Langlands.SchwartzIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiation of curves in Schwartz space
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable [CompleteSpace F] {f g : ℝ → 𝓢(E, F)} {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma deriv_proj [CompleteSpace G]
    (hd : ∀ x t, HasDerivAt (fun s ↦ f s x) (g t x) t)
    (hg : Continuous g) (L : 𝓢(E, F) →L[ℝ] G) (t : ℝ) :
    HasDerivAt (fun s ↦ L (f s)) (L (g t)) t := by
  have hi (a b : ℝ) : LCIntegrable g (volume.restrict (Set.Ioc a b)) :=
    ⟨hg.aestronglyMeasurable, fun _ hp ↦ (hp.comp hg).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self⟩
  have he : (fun s ↦ L (f s)) = fun s ↦ (∫ u in t..s, L (g u)) + L (f t) := by
    funext s
    obtain ⟨y, hy⟩ := (hi t s).exists_integral
    obtain ⟨z, hz⟩ := (hi s t).exists_integral
    rw [intervalIntegral, ← hy.clm L, ← hz.clm L, ← map_sub, ← map_add]
    congr 1
    ext x
    change _ = y x - z x + f t x
    rw [hy.eval, hz.eval, ← sub_eq_iff_eq_add]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd x u)
      ((hg.eval_const x).intervalIntegrable _ _)).symm
  have hc := L.continuous.comp hg
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

/-- If a curve's pointwise derivative is a continuous curve in Schwartz space,
then the slopes converge in Schwartz space. -/
lemma tendsto_slope_schwartz
    (hd : ∀ x t, HasDerivAt (fun s ↦ f s x) (g t x) t)
    (hg : Continuous g) (t : ℝ) :
    Tendsto (slope f t) (𝓝[≠] t) (𝓝 (g t)) := by
  rw [schwartzBound_withSeminorms.tendsto_nhds]
  intro n ε hε
  obtain ⟨V, _, _, _, L, h⟩ := exists_banach_norm (schwartzBound n : Seminorm ℝ 𝓢(E, F))
    (continuous_schwartzBound n)
  simpa only [h, slope_def_module, dist_eq_norm, map_sub, map_smul] using
    Metric.tendsto_nhds.mp (deriv_proj hd hg L t).tendsto_slope ε hε

lemma hasDerivAt_schwartz_clm
    (hd : ∀ x t, HasDerivAt (fun s ↦ f s x) (g t x) t)
    (hg : Continuous g) (L : 𝓢(E, F) →L[ℝ] G) (t : ℝ) :
    HasDerivAt (fun s ↦ L (f s)) (L (g t)) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((L.continuous.tendsto _).comp (tendsto_slope_schwartz hd hg t)).congr
    (fun s ↦ ?_)
  rw [Function.comp_apply, slope_def_module, slope_def_module, map_smul, map_sub]

end OAI.Analysis.Langlands

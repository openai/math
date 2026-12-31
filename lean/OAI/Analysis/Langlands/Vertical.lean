module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Shifting vertical contours

An infinite vertical contour can be shifted within a vertical strip of holomorphy,
if both contours are integrable and the integrand decays uniformly on horizontal
segments escaping to either end of the strip.
-/

namespace OAI.Analysis.Langlands

open Filter MeasureTheory Set
open scoped Topology

public section

open Complex (I)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {a b : ℝ}

/-- Shift a vertical contour, assuming horizontal integrals vanish in the limit. -/
theorem vertical_integral_eq_of_horizontal
    (hf : DifferentiableOn ℂ f {z | z.re ∈ uIcc a b})
    (ha : Integrable (fun t : ℝ ↦ f (a + t * I)))
    (hb : Integrable (fun t : ℝ ↦ f (b + t * I)))
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {u v : ι → ℝ}
    (hu : Tendsto u l atBot) (hv : Tendsto v l atTop)
    (hfu : Tendsto (fun i ↦ ∫ x : ℝ in a..b, f (x + u i * I)) l (𝓝 0))
    (hfv : Tendsto (fun i ↦ ∫ x : ℝ in a..b, f (x + v i * I)) l (𝓝 0)) :
    (∫ t : ℝ, f (a + t * I)) = ∫ t : ℝ, f (b + t * I) := by
  have la := (intervalIntegral_tendsto_integral ha hu hv).const_smul I
  have lb := (intervalIntegral_tendsto_integral hb hu hv).const_smul I
  have eq := tendsto_nhds_unique_of_eventuallyEq ((hfu.sub hfv).add lb) la (by
    refine Eventually.of_forall fun i ↦ sub_eq_zero.mp ?_
    exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ⟨a, u i⟩ ⟨b, v i⟩ (hf.mono fun _ hz ↦ hz.1))
  simpa only [sub_self, zero_add, smul_right_inj Complex.I_ne_zero] using eq.symm

/-- Shift a vertical contour, assuming uniform decay on the strip. -/
theorem vertical_integral_eq
    (hf : DifferentiableOn ℂ f {z | z.re ∈ uIcc a b})
    (ha : Integrable (fun t : ℝ ↦ f (a + t * I)))
    (hb : Integrable (fun t : ℝ ↦ f (b + t * I)))
    (h : ∀ ε > 0, ∃ T, ∀ z : ℂ, z.re ∈ uIcc a b → T ≤ |z.im| → ‖f z‖ ≤ ε) :
    (∫ t : ℝ, f (a + t * I)) = ∫ t : ℝ, f (b + t * I) := by
  have aux (y : ℝ → ℝ) (hy : Tendsto (fun t ↦ |y t|) atTop atTop) :
      Tendsto (fun t ↦ ∫ x : ℝ in a..b, f (x + y t * I)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let δ := ε / (|b - a| + 1)
    have hp : 0 < |b - a| + 1 := by positivity
    obtain ⟨T, hT⟩ := h δ (div_pos hε hp)
    filter_upwards [hy.eventually (eventually_ge_atTop T)] with t ht
    rw [dist_zero_right]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := δ) fun x hx ↦ hT _ (by simpa using uIoc_subset_uIcc hx)
        (by simpa using ht)) ?_
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
    simpa [mul_add] using hε
  exact vertical_integral_eq_of_horizontal hf ha hb tendsto_neg_atTop_atBot tendsto_id
    (aux _ (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot))
    (aux id tendsto_abs_atTop_atTop)

end

end OAI.Analysis.Langlands

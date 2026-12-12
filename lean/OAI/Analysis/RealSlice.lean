module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # The real slice of a complex coordinate space

Two holomorphic germs that agree on a neighborhood in the real slice agree
on a complex neighborhood. The proof applies the one-variable identity
theorem along each line `re z + t * im z`.
-/

namespace OAI.Analysis

open Complex Filter Metric Set Topology

/-- The coordinatewise inclusion of real tuples into complex tuples. -/
@[expose] public def complexifyTuple {ι : Type*} (x : ι → ℝ) : ι → ℂ :=
  fun i => x i

/-- Holomorphic germs on a finite complex coordinate space are determined by
their restrictions to the real slice at a real point. -/
public theorem eventuallyEq_of_eventuallyEq_realSlice {ι : Type*} [Fintype ι]
    {x : ι → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : (ι → ℂ) → E}
    (hf : AnalyticAt ℂ f (complexifyTuple x)) (hg : AnalyticAt ℂ g (complexifyTuple x))
    (h : ∀ᶠ y in 𝓝 x, f (complexifyTuple y) = g (complexifyTuple y)) :
    f =ᶠ[𝓝 (complexifyTuple x)] g := by
  let line (z : ι → ℂ) (t : ℂ) (i : ι) := (z i).re + (z i).im * t
  have continuousLine : Continuous fun p : (ι → ℂ) × ℂ => line p.1 p.2 := by
    unfold line
    fun_prop
  have analyticAlongLine : ∀ᶠ z in 𝓝 (complexifyTuple x), ∀ t ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ f (line z t) ∧ AnalyticAt ℂ g (line z t) := by
    apply (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
    intro t _
    have eqCenter : line (complexifyTuple x) t = complexifyTuple x := by
      funext i
      simp [line, complexifyTuple]
    exact (continuousLine.continuousAt (x := (complexifyTuple x, t))).eventually
      (p := fun w => AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w)
      (by
        change ∀ᶠ w in 𝓝 (line (complexifyTuple x) t), AnalyticAt ℂ f w ∧ AnalyticAt ℂ g w
        rw [eqCenter]
        exact hf.eventually_analyticAt.and hg.eventually_analyticAt)
  have continuousRe : Continuous (fun z : ι → ℂ => fun i => (z i).re) := by fun_prop
  filter_upwards [analyticAlongLine,
    (continuousRe.continuousAt (x := complexifyTuple x)).eventually h.eventually_nhds]
    with z hz ez
  rw [← show line z I = z from funext fun i => re_add_im (z i)]
  have analyticLine (t : ℂ) : AnalyticAt ℂ (line z) t :=
    analyticAt_pi_iff.mpr fun _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 0)
    (f := f ∘ line z) (g := g ∘ line z)
    (fun t ht => (hz t ht).1.comp (analyticLine t))
    (fun t ht => (hz t ht).2.comp (analyticLine t))
    (convex_closedBall ..).isPreconnected (by simp) ?_ (show I ∈ _ from by simp)
  have tendstoOfReal : Tendsto ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using (continuous_ofReal.continuousAt (x := 0)).continuousWithinAt.tendsto_nhdsWithin
      (show MapsTo ofReal ({0}ᶜ) ({0}ᶜ) from fun _ ht => ofReal_ne_zero.mpr ht)
  refine tendstoOfReal.frequently (Eventually.frequently ?_)
  let realLine (t : ℝ) (i : ι) := (z i).re + (z i).im * t
  have tendstoRealLine : Tendsto realLine (𝓝[≠] 0) (𝓝 (fun i => (z i).re)) := by
    rw [← show realLine 0 = (fun i => (z i).re) by funext; simp [realLine]]
    exact (show Continuous realLine by unfold realLine; fun_prop).continuousAt.mono_left
      nhdsWithin_le_nhds
  filter_upwards [tendstoRealLine.eventually ez] with t ht
  change f (line z t) = g (line z t)
  rwa [← show complexifyTuple (realLine t) = line z t by
    funext i
    simp [line, complexifyTuple, realLine]]

end OAI.Analysis

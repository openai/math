module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic

/-!
# Local inverses and constant maps over ℂ

An analytic map between complex Banach spaces has an analytic local inverse
where its Fréchet derivative is bijective. A map whose Fréchet derivative
vanishes on a neighborhood is constant on a smaller neighborhood.
-/

set_option autoImplicit false

namespace OAI.Analysis

open Filter Function Set Topology
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A complex analytic map with bijective Fréchet derivative has a local analytic
inverse, with both inverse identities holding on neighborhoods. -/
public theorem exists_analytic_localInverse [CompleteSpace E] [CompleteSpace F]
    {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (h : Bijective (fderiv ℂ f x)) :
    ∃ g : F → E, AnalyticAt ℂ g (f x) ∧
      (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ f x)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
  have hd : HasFDerivAt f L.toContinuousLinearMap x := hf.differentiableAt.hasFDerivAt
  have hc := hf.contDiffAt (n := ω)
  have hs := hc.hasStrictFDerivAt' hd (by simp)
  exact ⟨_, (hc.to_localInverse hd (by simp)).analyticAt, hs.eventually_left_inverse,
    hs.eventually_right_inverse⟩

/-- Vanishing Fréchet derivative near a point forces a map to be locally constant. -/
public theorem eventuallyEq_const_of_eventually_hasFDerivAt_zero
    {f : E → F} {x : E} (h : ∀ᶠ y in 𝓝 x, HasFDerivAt f (0 : E →L[ℂ] F) y) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ)
    (convex_ball ..).isPreconnected
    (fun y hy => (hb y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hb y hy).fderiv)
    hy (Metric.mem_ball_self hr)

/-- Shrink neighborhoods of two points so the given local inverse identities hold
on the specified subsets. -/
public theorem exists_open_localInverseOn {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {g : F → E} {w : E} {u : F}
    (af : AnalyticAt ℂ f w) (ag : AnalyticAt ℂ g u)
    {X : Set E} {Y : Set F} {Q : E → Prop}
    (e : f w = u)
    (hl : ∀ᶠ v in 𝓝 w, v ∈ X → Q v ∧ f v ∈ Y ∧ g (f v) = v)
    (hr : ∀ᶠ y in 𝓝 u, y ∈ Y → g y ∈ X ∧ f (g y) = y) :
    ∃ s t, IsOpen s ∧ IsOpen t ∧ w ∈ s ∧
      AnalyticOnNhd ℂ f s ∧ AnalyticOnNhd ℂ g t ∧
      (∀ v ∈ s ∩ X, Q v) ∧
      MapsTo f (s ∩ X) (t ∩ Y) ∧ MapsTo g (t ∩ Y) (s ∩ X) ∧
      InvOn g f (s ∩ X) (t ∩ Y) := by
  obtain ⟨s, hs, os, ws⟩ := mem_nhds_iff.mp (af.eventually_analyticAt.and hl)
  obtain ⟨t, ht, ot, ut⟩ := mem_nhds_iff.mp (ag.eventually_analyticAt.and hr)
  have a : AnalyticOnNhd ℂ f s := fun _ h => (hs h).1
  have b : AnalyticOnNhd ℂ g t := fun _ h => (ht h).1
  refine ⟨s ∩ f ⁻¹' t, t ∩ g ⁻¹' s, a.continuousOn.isOpen_inter_preimage os ot,
    b.continuousOn.isOpen_inter_preimage ot os, ⟨ws, show f w ∈ t from e.symm ▸ ut⟩,
    a.mono inter_subset_left, b.mono inter_subset_left,
    (fun _ hv => ((hs hv.1.1).2 hv.2).1), ?_, ?_,
    (fun _ hv => ((hs hv.1.1).2 hv.2).2.2), (fun _ hy => ((ht hy.1.1).2 hy.2).2)⟩
  · rintro v ⟨⟨vs, vt⟩, vx⟩
    obtain ⟨-, vy, ev⟩ := (hs vs).2 vx
    exact ⟨⟨vt, show g (f v) ∈ s from ev.symm ▸ vs⟩, vy⟩
  · rintro y ⟨⟨yt, ys⟩, hy⟩
    obtain ⟨yx, ey⟩ := (ht yt).2 hy
    exact ⟨⟨ys, show f (g y) ∈ t from ey.symm ▸ yt⟩, yx⟩

end OAI.Analysis

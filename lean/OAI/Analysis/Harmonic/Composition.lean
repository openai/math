module

public import OAI.Analysis.Harmonic.ThreeCircles
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Composition
-/

@[expose] public section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

namespace Subharmonic

variable {f : ℂ → ℝ} {s t : Set ℂ} {φ : ℂ → ℂ}

private theorem comp_regular (hf : Subharmonic f t) (ha : AnalyticOnNhd ℂ φ s)
    (hd : ∀ z ∈ s, deriv φ z ≠ 0) (hm : MapsTo φ s t) : Subharmonic (f ∘ φ) s := by
  have hc := hf.continuousOn.comp ha.continuousOn hm
  refine of_locally hc (fun z hz ↦ ?_)
  have hz' := interior_subset hz
  let ψ := (ha z hz').hasStrictDerivAt.localInverse _ _ _ (hd z hz')
  have hh : ∀ᶠ w in 𝓝 z, ψ (φ w) = w ∧ AnalyticAt ℂ ψ (φ w) :=
    ((ha z hz').hasStrictDerivAt.eventually_left_inverse _).and <|
      (ha z hz').continuousAt.eventually ((ha z hz').analyticAt_localInverse _).eventually_analyticAt
  let u := s ∩ {w | ψ (φ w) = w ∧ AnalyticAt ℂ ψ (φ w)}
  refine ⟨u, inter_mem (mem_interior_iff_mem_nhds.mp hz) hh, of_compare
    (hc.mono inter_subset_left) (fun c r hr hu F hF he ↦ ?_)⟩
  let K := φ '' closedBall c r
  have hk : IsCompact K := (isCompact_closedBall ..).image_of_continuousOn
    (ha.continuousOn.mono (hu.trans inter_subset_left))
  have hg : HarmonicOnNhd (fun x ↦ (F (ψ x)).re) K := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨e, hψ⟩ := (hu hw).2
    exact ((hF _ (e.symm ▸ hw)).comp hψ).harmonicAt_re
  have hs : K ⊆ t := image_subset_iff.mpr (fun _ hw ↦ hm (hu hw).1)
  have hi : ∀ x ∈ frontier K, f x ≤ (F (ψ x)).re := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hk.isClosed.frontier_subset hx
    rw [(hu hw).2.1]
    rcases (mem_closedBall.mp hw).lt_or_eq with hlt | eq
    · exfalso
      apply hx.2
      rw [mem_interior_iff_mem_nhds, ← (ha w (hu hw).1).hasStrictDerivAt.map_nhds_eq (hd _ (hu hw).1)]
      exact image_mem_map (mem_of_superset (isOpen_ball.mem_nhds hlt) ball_subset_closedBall)
    · exact (he w eq).le
  have hc₀ : c ∈ closedBall c r := mem_closedBall_self hr.le
  simpa only [Function.comp_apply, (hu hc₀).2.1] using (hf.mono hs).le_harmonic hk hg.continuousOn
    (fun _ hx ↦ hg _ (interior_subset hx)) hi (φ c) (mem_image_of_mem φ hc₀)

/-- Composition by a continuous map analytic on the interior. -/
theorem comp (hf : Subharmonic f t) (hc : ContinuousOn φ s)
    (ha : AnalyticOnNhd ℂ φ (interior s)) (hm : MapsTo φ s t) :
    Subharmonic (f ∘ φ) s := by
  refine of_punctured (hf.continuousOn.comp hc hm) (fun z hz ↦ ?_)
  have hn := isOpen_interior.mem_nhds hz
  rcases (ha z hz).deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hn h)
    refine ⟨ball z r, ball_mem_nhds z hr, (const (f (φ z))).congr (fun w hw ↦ ?_)⟩
    exact congrArg f (isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball z r).isPreconnected
      (ha.differentiableOn.mono (hs.trans inter_subset_left))
      (fun _ hx ↦ (hs hx).2) hw.1 (mem_ball_self hr))
  · obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hn (eventually_nhdsWithin_iff.mp h))
    exact ⟨ball z r, ball_mem_nhds z hr, hf.comp_regular
      (fun _ hw ↦ ha _ (hs hw.1).1) (fun _ hw ↦ (hs hw.1).2 hw.2)
      (fun _ hw ↦ hm (interior_subset (hs hw.1).1))⟩

theorem comp_analytic (hf : Subharmonic f t) (ha : AnalyticOnNhd ℂ φ s) (hm : MapsTo φ s t) :
    Subharmonic (f ∘ φ) s :=
  hf.comp ha.continuousOn (fun _ hz ↦ ha _ (interior_subset hz)) hm

theorem comp_closedBall (hf : Subharmonic f t) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : DiffContOnCl ℂ φ (ball c r)) (hm : MapsTo φ (closedBall c r) t) :
    Subharmonic (f ∘ φ) (closedBall c r) := by
  refine hf.comp ?_ ?_ hm
  · rw [← closure_ball _ hr.ne']; exact ha.2
  · rw [interior_closedBall _ hr.ne']; exact ha.1.analyticOnNhd isOpen_ball

end Subharmonic

end OAI.Analysis.Harmonic

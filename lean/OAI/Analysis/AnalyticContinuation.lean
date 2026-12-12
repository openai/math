module

public import Mathlib.Analysis.Complex.RemovableSingularity

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.Indicator

/-!
# Isolated zeros by analytic continuation

A nonzero holomorphic germ controls the zeros of a continuous branch on a
preconnected open set when the branch is holomorphic off its zeros.
-/

public section

namespace OAI.Analysis

open Set Filter Topology

variable {d : Set ℂ}

/-- If a continuous complex function is analytic off its zeros and agrees locally
with a holomorphic function that is nonzero there, its zeros are isolated
throughout the preconnected domain. -/
theorem eventually_ne_zero_of_eq_analytic_germ {g q : ℂ → ℂ} (hd : IsOpen d) (hc : IsPreconnected d)
    (cg : ContinuousOn g d) (ag : ∀ z ∈ d, g z ≠ 0 → AnalyticAt ℂ g z)
    (aq : AnalyticOnNhd ℂ q d) {t} (ht : t ∈ d) (hqt : q t ≠ 0) (h : g =ᶠ[𝓝 t] q) :
    ∀ z ∈ d, ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 := by
  classical
  let s := {z | g =ᶠ[𝓝 z] q}
  let b := s.indicator q
  have inside {z} (hz : g =ᶠ[𝓝 z] q) : b =ᶠ[𝓝 z] q :=
    hz.eventuallyEq_nhds.mono fun y hy => indicator_of_mem (show y ∈ s from hy) _
  have cut z (hz : z ∈ d) (hn : q z ≠ 0) : AnalyticAt ℂ b z := by
    by_cases h : g =ᶠ[𝓝 z] q
    · exact (aq z hz).congr (inside h).symm
    have m : ∀ᶠ y in 𝓝[≠] z, g y ≠ q y := by
      by_cases he : g z = q z
      · exact ((ag z hz (he ▸ hn)).eventually_eq_or_eventually_ne (aq z hz)).resolve_left h
      exact eventually_nhdsWithin_of_eventually_nhds
        (((cg.continuousAt (hd.mem_nhds hz)).ne_iff_eventually_ne (aq z hz).continuousAt).mp he)
    apply (analyticAt_const (v := (0 : ℂ))).congr
    filter_upwards [eventually_nhdsWithin_iff.mp m] with y hy
    refine (indicator_of_notMem (s := s) ?_ q).symm
    rcases eq_or_ne y z with rfl | hne
    · exact h
    · exact fun e => hy hne (EventuallyEq.eq_of_nhds e)
  have nz z (hz : z ∈ d) : ∀ᶠ y in 𝓝[≠] z, q y ≠ 0 :=
    (aq z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
      hqt (aq.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz e ht)
  have ab : AnalyticOnNhd ℂ b d := by
    intro z hz
    by_cases h : q z ≠ 0
    · exact cut z hz h
    push Not at h
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [nz z hz, mem_nhdsWithin_of_mem_nhds (hd.mem_nhds hz)]
        with y hy yd
      exact (cut y yd hy).differentiableAt
    unfold ContinuousAt
    have e : b z = 0 := by simp [b, indicator, h]
    rw [e]
    apply squeeze_zero_norm (fun y => norm_indicator_le_norm_self _ _)
    simpa [h] using (aq z hz).continuousAt.norm.tendsto
  have e := ab.eqOn_of_preconnected_of_eventuallyEq aq hc ht (inside h)
  intro z hz
  filter_upwards [nz z hz, mem_nhdsWithin_of_mem_nhds (hd.mem_nhds hz)] with y hy yd
  by_cases m : y ∈ s
  · exact (EventuallyEq.eq_of_nhds m).trans_ne hy
  exact (hy ((e yd).symm.trans (indicator_of_notMem m _))).elim

end OAI.Analysis

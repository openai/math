module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.NearbyMarking

/-!
# Towards zero
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open Function Filter _root_.Topology

lemma q_surj {w : ℂ} (h : w ≠ 0) : ∃ τ, Puiseux.q τ = w :=
  ⟨Periodic.invQParam 1 w, by rw [Puiseux.q_eq]; exact Periodic.qParam_right_inv one_ne_zero h⟩

lemma tendsto_eq_q {X : Type} [TopologicalSpace X] [T2Space X]
    {x y : X} {f g : ℂ → X} {r : ℝ} (hr : 0 < r)
    (hf : Tendsto f (𝓝[≠] 0) (𝓝 x)) (hg : Tendsto g (𝓝[≠] 0) (𝓝 y))
    (h : ∀ τ, ‖Puiseux.q τ‖ ≤ r → f (Puiseux.q τ) = g (Puiseux.q τ)) :
    x = y := by
  refine tendsto_nhds_unique_of_eventuallyEq hf hg ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) hr)] with z hz hn
  obtain ⟨τ,rfl⟩ := q_surj hz
  exact h τ (mem_ball_zero_iff.mp hn).le

lemma at_zero_q {X : Type} [TopologicalSpace X] [T2Space X]
    {f g : ℂ → X} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ τ, ‖Puiseux.q τ‖ ≤ r → f (Puiseux.q τ) = g (Puiseux.q τ)) :
    f 0 = g 0 :=
  tendsto_eq_q hr hf.continuousWithinAt hg.continuousWithinAt h

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

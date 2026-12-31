module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsACoupling
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Branch

/-!
Brownian approximation up to o(√n) on the branching process. Inputs:
a drift-corrected martingale and a Poisson corrector for its one-step
variance. The output includes a local transfer, to any probability law
which locally produces samples AC in the reference interval.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option autoImplicit false

open Stat
open Set
open scoped Asymptotics

@[expose] public section

def ApproxPath (drift σ : ℝ) (total : ℕ → ℝ) (w : WPath) : Prop :=
  (fun n : ℕ => total n - drift * n - σ * w n) =o[atTop] fun n => Real.sqrt (n : ℝ)

/-- Moment hypotheses used in embedding the cost fluctuations.
`read a n` need not be Borel; it must agree to bounded error with
the martingale score along the branch. -/
structure TreeData {α : Type} (step : α → Branch α) (read : α → ℕ → ℝ → ℝ)
    (score corrector : α → ℝ) (drift σ : ℝ) : Prop where
  widths : ∃ p : ℝ, 0 < p ∧ ∀ a i, i < (step a).size →
    (step a).width i ∈ Icc p (1 - p)
  read_zero : ∃ C, ∀ a x, x ∈ Icc 0 1 → |read a 0 x - score a| ≤ C
  read_succ (a i) : i < (step a).size → ∀ n x, x ∈ Icc 0 1 →
    read a (n+1) ((step a).into i x) = read ((step a).child i) n x
  score_step : ∃ C, ∀ a i, i < (step a).size →
    |score ((step a).child i) - score a| ≤ C
  corrector_bound : ∃ C, ∀ a, |corrector a| ≤ C
  sigma_pos : 0 < σ
  mean (a) : (step a).avg (fun i => score ((step a).child i)) = score a + drift
  variance (a) :
    (step a).avg (fun i =>
      (score ((step a).child i) - score a - drift)^2 + corrector ((step a).child i)) =
        σ^2 + corrector a

class TreeAPI : Prop where
  couple {α X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X]
    {step : α → Branch α} {read : α → ℕ → ℝ → ℝ}
    {score corrector : α → ℝ} {drift σ : ℝ}
    {μ : Measure X} [IsProbabilityMeasure μ] {total : ℕ → X → ℝ} :
    TreeData step read score corrector drift σ →
    (∀ᵐ x ∂μ, ∃ O ∈ 𝓝 x, ∃ (ξ : X → ℝ) (a : α),
      MeasurableSet O ∧ ContinuousOn ξ O ∧ (μ.restrict O).map ξ ≪ volume ∧
      MapsTo ξ O (Icc 0 1) ∧
      ∀ y ∈ O, ∃ C, ∀ n, |total n y - read a n (ξ y)| ≤ C) →
    Coupling μ (fun x => ApproxPath drift σ (fun n => total n x))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

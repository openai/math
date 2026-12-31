module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Target
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.CostLaw

/-!
# Statistics supplied by a suitable dynamical target

Here is the input needed of the parameterization by the disk label `y`.
At every label we require a local C¹ bi-Lipschitz chart into
target coordinates. On each chart the drive is fixed as `y` varies, with its
initial position given by the chart coordinates. All the drives follow
a common reference pattern up to phase and summable errors.

The cumulative bills need only agree to bounded errors with drive
cost totals. We allow time and space unit conversions:
one step in the bill sequence corresponds to a fixed positive stride
in turns; one unit of drive cost corresponds to a fixed scale factor
in the bill.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
namespace Target

open Set Filter Topology

/-- The cost totals locally represent the bills `B`. -/
def Fits (T : Target) (Ω : Set (V 2)) (p : Drive (V 2)) (stride : ℕ) (scale : ℝ)
    (D : Set Law.Plane) (B : Law.Plane → ℕ → ℝ) : Prop :=
  ∀ y ∈ D,
    ∃ (d : Drive (V 2)) (ξ : Law.Plane → V 2) (C : ℝ), ∃ U ∈ 𝓝 y,
      T.Follows d p ∧
      0 < C ∧
      (∀ x ∈ U, ∀ z ∈ U,
        dist (ξ x) (ξ z) ≤ C * dist x z ∧ dist x z ≤ C * dist (ξ x) (ξ z)) ∧
      ContDiffAt ℝ 1 ξ y ∧
      Filter.map ξ (𝓝 y) = 𝓝 (ξ y) ∧
      MapsTo ξ U Ω ∧
      ∀ x ∈ U, ∃ K, ∀ n, |B x n - scale * d.total (n * stride) (ξ x)| ≤ K

/-- If the turns follow a pattern then there are drift and diffusion
constants and spectrum profile giving the cost law. We give quantitative
width in units `scale * stride`, as well as absolute band bounds from
bounds for single-turn costs in the pattern. These do not depend on the
parameterization, drive errors, or phase offsets. -/
def GivesLaw (T : Target) (Ω : Set (V 2)) : Prop :=
  ∀ p, T.Pattern p →
    ∀ stride : ℕ, 0 < stride → ∀ scale : ℝ, 0 < scale →
      ∃ (c τ : ℝ) (P : Law.Profile), 0 < τ ∧
        scale * stride * (1/2) ≤ P.hi - P.lo ∧
        (∀ a b : ℝ, (∀ n x, x ∈ disk → (p n).cost x ∈ Icc a b) →
          P.band ⊆ Icc (scale * stride * a) (scale * stride * b)) ∧
        ∀ D B, IsOpen D → T.Fits Ω p stride scale D B → Law.CostLaw c τ P D B

end Target

/-- Output contract of the stochastic construction. -/
class StochasticTarget : Prop where
  exists_target : ∃ (T : Target) (Ω : Set (V 2)), T.GivesLaw Ω ∧ T.Geometry Ω

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

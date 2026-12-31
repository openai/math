module

public import OAI.Analysis.Fourier.RealSobolev.WeightedCoefficients
public import OAI.Analysis.VectorCalculus.Intrinsic

/-!
# The curl equation with imposed motion

For H³ data, vorticity is continuous in space, and two more spatial
derivatives of vorticity are defined in L². We give the strong equation
in unitary real Fourier coordinates. The multiplier for curl sends r
to the function ξ ↦ −2π ξ × r(−ξ).
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open _root_.MeasureTheory Set Analysis.VectorCalculus Analysis.Fourier.RealSobolev
open scoped Real ContDiff

local notation "L²ᵥ" => Lp R3 2 (volume (α := R3))

/-- A strong solution uses C([0,T], H³) and C¹([0,T], H¹).
The initial condition and incompressibility are pointwise in the continuous
representative. The vorticity derivative is an L² derivative in time. -/
structure IsStrongVorticitySolution (ν T : ℝ) (h : ℝ → R3 → R3)
    (f : R3 → R3) (u : ℝ → R3 → R3) : Prop where
  init : u 0 = f
  representative : ∀ t ∈ Icc 0 T, Continuous (u t)
  continuous : ∃ v : ℝ → L²ᵥ, ContinuousOn v (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasWeightedCoefficients 3 0 1 (u t) (v t)
  c1 : ∃ v : ℝ → L²ᵥ, ContDiffOn ℝ 1 v (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, HasWeightedCoefficients 1 0 1 (u t) (v t)
  divergence : ∀ t ∈ Icc 0 T, ∀ x, LinearMap.trace ℝ R3 (fderiv ℝ (u t) x).toLinearMap = 0
  equation : ∃ q : ℝ → L²ᵥ,
    (∀ t ∈ Icc 0 T, HasWeightedCoefficients 0 0 1 (curl (u t)) (q t)) ∧
    ∀ t ∈ Icc 0 T, ∃ r y : L²ᵥ,
      HasWeightedCoefficients 0 0 1 (fun x => cross (u t x + h t x) (curl (u t) x)) r ∧
      HasDerivWithinAt q y (Icc 0 T) t ∧
      ∀ᵐ ξ ∂MeasureTheory.volume, y ξ =
        (-(2 * π)) • cross ξ (r (-ξ)) - (ν * (2 * π * ‖ξ‖) ^ 2) • q t ξ

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace

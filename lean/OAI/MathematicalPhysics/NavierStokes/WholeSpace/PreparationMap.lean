module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.ImposedMotion
public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.RetracedFlow

/-!
# Terminal preparation by imposed motion

Both the impulse and the terminal velocity are described by their
weighted Fourier coefficients. This puts the seed, the Leray target
and the derivative estimates for the endpoint map in the L² norm.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open Set _root_.MeasureTheory Analysis.VectorCalculus Analysis.Fourier.RealSobolev
open scoped Real ContDiff Laplacian RealInnerProductSpace

local notation "L²ᵥ" => Lp R3 2 (volume (α := R3))

/-- The strong solution has a smooth physical representative up to both
endpoints. It satisfies the curl equation pointwise there, with
one-sided time derivatives. Uniqueness is in the full strong class. -/
structure IsVorticityEndpoint (ν T : ℝ) (h : ℝ → R3 → R3)
    (f : R3 → R3) (u : ℝ → R3 → R3) : Prop where
  solves : IsStrongVorticitySolution ν T h f u
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ)
  classical : ∀ t ∈ Icc 0 T, ∀ x,
    HasDerivWithinAt (fun s => curl (u s) x)
      (curl (fun y => cross (u t y + h t y) (curl (u t) y)) x + ν • Δ (curl (u t)) x) (Icc 0 T) t
  unique : ∀ v, IsStrongVorticitySolution ν T h f v → EqOn v u (Icc 0 T)

/-- A finite-rank linear seed with operator norm measured in Hˡ. -/
structure IsLocalizedSeed {Z : Submodule ℝ (L²ᵥ)} (U : Set R3) (l : ℕ) (ε : ℝ)
    (L : Z →ₗ[ℝ] (R3 → R3)) : Prop where
  finite_rank : FiniteDimensional ℝ (LinearMap.range L)
  smooth : ∀ p, ContDiff ℝ ∞ (L p)
  compact : ∀ p, HasCompactSupport (L p) ∧ tsupport (L p) ⊆ U
  solenoidal : ∀ p x, LinearMap.trace ℝ R3 (fderiv ℝ (L p) x).toLinearMap = 0
  small : ∃ B : Z →L[ℝ] L²ᵥ, ‖B‖ < ε ∧ ∀ p, HasWeightedCoefficients l 0 1 (L p) (B p)

/-- The terminal map A approximates the Leray projection P of the impulse.
P divides out one Sobolev order, as the impulse has one more than the target. -/
structure IsPreparationMap {Z : Submodule ℝ (L²ᵥ)} (m J : ℕ) (ρ σ ν T M ε : ℝ)
    (h : ℝ → R3 → R3) (L : Z →ₗ[ℝ] (R3 → R3)) (A : Z → L²ᵥ) : Prop where
  reaches : ∀ p, ‖p‖ ≤ M → ∃ u, IsVorticityEndpoint ν T h (L p) u ∧
    HasWeightedCoefficients m ρ σ (u T) (A p)
  smooth : ∀ p, ‖p‖ ≤ M → ContDiffAt ℝ ∞ A p
  approximation : ∃ P : Z →L[ℝ] L²ᵥ,
    (∀ p : Z, ∀ᵐ ξ ∂volume, P p ξ =
      (Real.sqrt (1 + (2 * π * ‖ξ‖) ^ 2))⁻¹ •
        (p.val ξ - (inner ℝ ξ (p.val ξ) / ‖ξ‖ ^ 2) • ξ)) ∧
    ∀ p, ‖p‖ ≤ M → ∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun q => A q - P q) p‖ ≤ ε / 2

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace

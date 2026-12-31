module

public import Mathlib

-- Match the instances selected by the solution's narrower Mathlib imports.
attribute [-instance] instCommCStarAlgebraComplex LocallyConvexSpace.toPolynormableSpace

/-!
# Preparing a terminal velocity by a closed motion

Theorem 1.1 of *Robust blowup in unforced 3D Navier–Stokes I*.

The control space depends only on the two balls. One retraced motion
and one linear seed map work for every impulse in the prescribed ball
and every viscosity in the interval.

The space Z represents impulses supported in K. Its real Fourier
coordinates include the Gevrey weight, so their L² norm measures the
Gevrey norm. The target is the Leray projection of the impulse.
-/

namespace OAI.Analysis.Fourier.RealSobolev

public section

open _root_.MeasureTheory
open scoped Real FourierTransform

/-- The physical representative f has weighted coefficients q. With ρ = 0
this uses just the inhomogeneous Sobolev weight of order k. -/
inductive HasWeightedCoefficients {d m : ℕ} (k : ℕ) (ρ σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (q : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume (α := EuclideanSpace ℝ (Fin d)))) : Prop
  | of_fourier (z : Lp (EuclideanSpace ℂ (Fin m)) 2
      (volume (α := EuclideanSpace ℝ (Fin d))))
      (physical : z =ᵐ[volume] fun x => WithLp.toLp 2 (fun j => (f x j : ℂ)))
      (spectral :
        let F := 𝓕 z
        ∀ᵐ ξ ∂volume,
          let r := 2 * π * ‖ξ‖
          let w := Real.sqrt (1 + r ^ 2) ^ k * Real.exp (ρ * r ^ σ)
          WithLp.toLp 2 (fun j => (q ξ j : ℂ)) =
            w • (((1 + Complex.I) / 2) • F ξ + ((1 - Complex.I) / 2) • F (-ξ)))

end

end OAI.Analysis.Fourier.RealSobolev

namespace OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

abbrev V (d : ℕ) (𝕜 : Type := ℝ) := EuclideanSpace 𝕜 (Fin d)

abbrev R3 := V 3

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

def unitVec (i : Fin d) : V d 𝕜 := EuclideanSpace.single i 1

def cross (v w : V 3 𝕜) : V 3 𝕜 :=
  !₂[v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def partialDeriv (i : Fin d) (f : V d → E) (x : V d) : E :=
  fderiv ℝ f x (unitVec i)

def curl (u : R3 → V 3 𝕜) (x : R3) : V 3 𝕜 :=
  !₂[partialDeriv 1 u x 2 - partialDeriv 2 u x 1, partialDeriv 2 u x 0 -
    partialDeriv 0 u x 2, partialDeriv 0 u x 1 - partialDeriv 1 u x 0]

end

end OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open Set Filter Metric _root_.MeasureTheory
open Analysis.VectorCalculus Analysis.Fourier.RealSobolev
open scoped Real ContDiff Laplacian Topology

local notation "L²ᵥ" => Lp R3 2 (volume (α := R3))

/-- The fixed space of imposed velocities. The polynomial witnesses are
global, while agreement with their gradients is required on the inner ball. -/
structure IsCubicControlSpace (B Bplus : Set R3) (S : Submodule ℝ (R3 → R3)) : Prop where
  finiteDimensional : FiniteDimensional ℝ S
  dim : Module.finrank ℝ S = 15
  smooth : ∀ u ∈ S, ContDiff ℝ ∞ u
  solenoidal : ∀ u ∈ S, ∀ x, LinearMap.trace ℝ R3 (fderiv ℝ u x).toLinearMap = 0
  support : ∃ K : Set R3, IsCompact K ∧ K ⊆ Bplus ∧ ∀ u ∈ S, Function.support u ⊆ K
  harmonic : ∀ u ∈ S, ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ 3 ∧
    let φ := MvPolynomial.aeval (fun i (x : R3) => x i) P
    Δ φ = 0 ∧ EqOn u (gradient φ) B

/-- A small imposed motion, with a rest between the two traversals. -/
structure IsRetracedFlow (S : Submodule ℝ (R3 → R3)) (T d : ℝ)
    (h : ℝ → R3 → R3) (F : ℝ → R3 ≃ R3) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry h)
  allowed : ∀ t, h t ∈ S
  support : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo 0 T ∧ Function.support h ⊆ K
  ode : ∀ t x, HasDerivAt (fun r => F r x) (h t (F t x)) t
  maps : ContDiff ℝ ∞ (fun z : ℝ × R3 => F z.1 z.2)
  inverse : ContDiff ℝ ∞ (fun z : ℝ × R3 => (F z.1).symm z.2)
  volume_preserving : ∀ t x, (fderiv ℝ (F t) x).det = 1
  start : ∀ x, F 0 x = x
  excursion : ∃ e < d, ∀ t x, dist (F t x) x ≤ e
  retrace : ∃ r b : ℝ, 0 < r ∧ r < b ∧ b + r < T ∧
    (∀ t ∈ Icc r b, F t = F r) ∧
    (∀ t ∈ Icc 0 r, F (b + t) = F (r - t)) ∧
    ∀ t ∈ Icc (b + r) T, ∀ x, F t x = x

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

/-- Prepare the prescribed Leray-projected impulses to a uniform tolerance
in the Gevrey norm, including derivatives through order J. At ρ = 0
these are the ordinary Hᵐ bounds. -/
theorem prepare_vorticity (x : R3) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ S, IsCubicControlSpace (ball x r) (ball x R) S ∧
      ∀ K U : Set R3, IsCompact K → IsOpen U → K ⊆ U → closure U ⊆ ball x r →
      ∀ (m : ℕ) (ρ σ : ℝ), 3 ≤ m → 0 ≤ ρ → 0 < σ → σ < 1 →
        ∃ Z : Submodule ℝ (L²ᵥ), IsClosed (Z : Set (L²ᵥ)) ∧
          (∀ q, q ∈ Z ↔ ∃ p : R3 → R3, Continuous p ∧ Function.support p ⊆ K ∧
            HasWeightedCoefficients (m + 1) ρ σ p q) ∧
          ∀ (l J : ℕ) (M a b ε d : ℝ), 0 < M → 0 < a → a ≤ b → 0 < ε → 0 < d →
            ∀ᶠ T in 𝓝[>] (0 : ℝ), ∃ h F, IsRetracedFlow S T d h F ∧
              ∃ L : Z →ₗ[ℝ] (R3 → R3), IsLocalizedSeed U l ε L ∧
                ∀ ν ∈ Icc a b, ∃ A, IsPreparationMap m J ρ σ ν T M ε h L A := by sorry

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace

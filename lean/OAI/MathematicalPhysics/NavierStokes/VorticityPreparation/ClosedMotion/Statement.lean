module

public import OAI.Analysis.Fourier.WeightedSobolev.Definition
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Curl
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Tracking

/-!
# Statement: Paper I, theorem “Simultaneous preparation”

See `SimultaneousPreparation`. Notation:

* `Motion` is the particle motion itself, `velocity` the imposed `h`.
* `weight` data (a `Weight`) include `order`, `rho`, `sigma`; the norm
  on `HartleySpace w` is precisely the weighted Sobolev Hilbert norm (Fourier
  normalization with angular frequency `2π ξ`; real Hartley transform).
  `Sobolev k` is the ordinary inhomogeneous `H^k`, i.e. `rho = 0`.
  We write a field in such a space as a function via its continuous
  representative when one exists, automatic for order ≥ 2.
* `SobolevSolution.CurlSolves` is (eq:curl) in the indicated strong class, with the
  vorticity equation read in `H^0`.

We give the terminal map on the open ball of radius `M + 1`,
to make all variations about points with norm ≤ `M` unambiguous.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.ClosedMotion

open Set Filter Metric
open scoped ContDiff Topology FastVector FastLp FastSob

/-- Particle motion from rest, paused and exactly retraced. -/
structure IsExperiment (S : Submodule ℝ (R3 → R3)) (T d : ℝ)
    (F : Motion) : Prop where
  start : F 0 = id
  finish : F T = id
  smooth : ContDiff ℝ ∞ (Function.uncurry F.velocity)
  allowed : ∀ t, F.velocity t ∈ S
  at_rest : ∃ a > 0, ∀ t < a, F.velocity t = 0
  stopped : ∀ t ≥ T / 2, F.velocity t = 0
  small : ∀ t x, dist (F t x) x ≤ d / 2
  retrace : ∃ r b : ℝ, 0 < r ∧ r < b ∧ b + r < T ∧
    (∀ t ∈ Icc r b, F t = F r) ∧
    (∀ t ∈ Icc 0 r, F (b + t) = F (r - t)) ∧
    (∀ t ∈ Icc (b + r) T, F t = id)

/-- Smooth strong solution, unique even among strong solutions,
with specified terminal velocity. -/
def Reaches (ν : ℝ) (h : ℝ → R3 → R3) (f : R3 → R3) (T : ℝ)
    (v : R3 → R3) : Prop :=
  ∃ g : Sobolev 3 R3, (g : R3 → R3) = f ∧
  ∃ u, SobolevSolution.CurlSolves ν 1 h g T u ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 => u z.1 z.2) (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => curl (u s) x)
      (curl (fun y => cross (u t y + h t y) (curl (u t) y)) x +
        ν • coordLaplacian (curl (u t)) x) (Icc 0 T) t) ∧
    (∀ x, u T x = v x) ∧
    ∀ u', SobolevSolution.CurlSolves ν 1 h g T u' → EqOn u' u (Icc 0 T)

variable {w : Weight} {Z : Submodule ℝ (HartleySpace (w.up 1) R3)} {l : ℕ}

/-- A small finite-rank seed map with smooth compactly supported
solenoidal outputs. -/
structure IsSeed (U : Set R3) (ε : ℝ) (L : Z →L[ℝ] Sobolev l R3) : Prop where
  finite_rank : ∃ F : Z →ₗ[ℝ] (R3 → R3),
    FiniteDimensional ℝ (LinearMap.range F) ∧ ∀ p x, F p x = L p x
  small : ‖L‖ < ε
  smooth : ∀ p, ContDiff ℝ ∞ (L p)
  compact : ∀ p, HasCompactSupport (L p : R3 → R3)
  support : ∀ p, tsupport (L p : R3 → R3) ⊆ U
  div : ∀ p, coordDivergence (L p) = 0

/-- Desired velocity, i.e. Leray projection of the impulse,
read at one lower order. -/
def target {𝕜 : Type} [RCLike 𝕜] (w : Weight) :
    HartleySpace (w.up 1) (V 3 𝕜) →L[ℝ] HartleySpace w (V 3 𝕜) :=
  (HartleySpace.toWeight w).comp HartleySpace.leray

/-- Successful simultaneous preparation. -/
def Success (a b T M : ℝ) (J : ℕ) (ε : ℝ) (F : Motion)
    (L : Z →L[ℝ] Sobolev l R3) : Prop :=
  ∀ ν ∈ Icc a b, ∃ A : Z → HartleySpace w R3,
    (∀ p, ‖p‖ < M + 1 → Reaches ν F.velocity (L p) T (A p)) ∧
    (∀ p, ‖p‖ < M + 1 → ContDiffAt ℝ ∞ A p) ∧
    ∀ p, ‖p‖ ≤ M → ∀ j ≤ J,
      ‖iteratedFDeriv ℝ j (fun q => A q - target w q) p‖ ≤ ε / 2

/-- Paper I, simultaneous preparation. The same motion and arbitrarily
small linear seed map work to arbitrary accuracy on an impulse ball
throughout a compact viscosity interval, including for all variations
through a given order, at any sufficiently short prescribed duration. -/
def SimultaneousPreparation : Prop :=
  ∀ x : R3, ∀ r R : ℝ, 0 < r → r < R →
    ∃ S, IsControlSpace (ball x r) (ball x R) S ∧
      ∀ K U : Set R3, IsCompact K → IsOpen U → K ⊆ U → closure U ⊆ ball x r →
      ∀ w : Weight, 3 ≤ w.order → (w.sigma < 1 ∨ w.rho = 0) →
        ∃ Z : Submodule ℝ (HartleySpace (w.up 1) R3),
          (∀ p : HartleySpace (w.up 1) R3, p ∈ Z ↔ ∀ y ∉ K, p y = 0) ∧
            IsClosed (Z : Set (HartleySpace (w.up 1) R3)) ∧
          ∀ (l J : ℕ) (M a b ε d : ℝ), 0 < M → 0 < a → a ≤ b → 0 < ε → 0 < d →
            ∀ᶠ T in 𝓝[>] (0 : ℝ), ∃ F, IsExperiment S T d F ∧
              ∃ L : Z →L[ℝ] Sobolev l R3, IsSeed U ε L ∧ Success a b T M J ε F L

end VorticityPreparation.ClosedMotion

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
public import OAI.Analysis.VectorCalculus.DistributionalDivergence
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.OrthogonalTransformations
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Decay

/-!
# The history data needed for the limiting argument

Paper V §§9.1–9.3. Interface:

* `Plume.Good`: history with epoch-start frames, lifespan, singular site.
* `Locks`: exponential locking fields used here — e.g., we will have
  *whole space* velocity comparison at the start of every epoch in the
  epoch's own frame. (In particular we won't need to compose frame changes
  and use comparisons in shells of preceding epochs as in §9.2.)
* `Starter`: which launches are covered.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob
open Set

structure Plume (ν : ℝ) where
  f : Sobolev 3 R3
  T : ℝ
  z : R3
  τ : ℕ → ℝ
  ℓ : ℕ → ℝ
  U : ℕ → O3
  O : ℕ → R3

namespace Plume

variable {ν : ℝ} (p : Plume ν)

def vel (t : ℝ) : R3 → R3 := SobolevSolution.solution ν 1 p.f t

def μ (i : ℕ) : ℝ := p.ℓ (i + 1) / p.ℓ i

def R (i : ℕ) : O3 := (p.U i)⁻¹ * p.U (i + 1)

/-- Epoch-center increment in that epoch's frame. -/
def step (i : ℕ) : R3 := (p.ℓ i)⁻¹ • (p.U i)⁻¹ (p.O (i+1) - p.O i)

def duration (i : ℕ) : ℝ := (p.τ (i+1) - p.τ i) / p.ℓ i ^ 2

/-- Laboratory velocity in epoch units at start. -/
def raw (i : ℕ) (y : R3) : R3 :=
  p.ℓ i • (p.U i)⁻¹ (p.vel (p.τ i) (p.O i + p.ℓ i • (p.U i) y))

structure Good (n P : ℝ) : Prop where
  sol : Solenoidal p.f
  life : SobolevSolution.lifespan ν 1 p.f = p.T
  time (i : ℕ) : p.τ i ∈ Ico 0 p.T
  next (i : ℕ) : p.τ i < p.τ (i + 1)
  pos (i : ℕ) : 0 < p.ℓ i
  remaining (i : ℕ) : p.T - p.τ i ∈ Icc (p.ℓ i ^ 2 / 2) (3 * p.ℓ i ^ 2)
  ratio (i : ℕ) : p.μ i ∈ Icc (1 / (2 * n)) (2 / n)
  origin (i : ℕ) : dist p.z (p.O i) ≤ P * p.ℓ i
  orientation (i : ℕ) : O3.det (p.U i) = 1
  speed : ∀ t ∈ Ico 0 p.T, ∀ x,
    ‖p.vel t x‖ ≤ P + P / (Real.sqrt (p.T - t) + ‖x - p.z‖)
  lip (i : ℕ) (x y : R3) :
    dist (p.vel (p.τ i) x) (p.vel (p.τ i) y) ≤ P / p.ℓ i ^ 2 * dist x y

structure LocksWith (q : Plume ν) (σ : ℕ) : Prop where
  ratio : Decays fun i => dist (p.μ i) (q.μ (i+σ))
  rot : Decays fun i => dist (p.R i) (q.R (i+σ))
  step : Decays fun i => dist (p.step i) (q.step (i+σ))
  duration : Decays fun i => dist (p.duration i) (q.duration (i+σ))
  velocity : ∃ δ : ℕ → ℝ, Decays δ ∧ ∀ᶠ i in Filter.atTop,
    ∀ y, dist (p.raw i y) (q.raw (i+σ) y) ≤ δ i

end Plume

variable {ν : ℝ}

def Locks (A : Set (Plume ν)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, ∀ σ ≤ 1, Plume.LocksWith p q σ

/-- The family includes smooth launches from a high-Sobolev neighborhood. -/
def Starter (A : Set (Plume ν)) : Prop :=
  ∃ k ≥ 3, ∃ seed : Sobolev k R3, Solenoidal seed ∧ (∀ j, MemSob (.polynomial j) seed) ∧
    ∃ r > (0 : ℝ),
    ∀ f : Sobolev k R3, Solenoidal f → dist f seed < r →
    (∀ j, MemSob (.polynomial j) f) →
    ∃ p ∈ A, (p.f : R3 → R3) = f

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

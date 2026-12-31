module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.Definition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Jump.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.SeparatedPeriods

/-!
# Finite-time blowup on large tori

We represent the torus by periodic functions on its covering space.
Lifespan and velocity refer to the repository's unforced bounded mild
Navier–Stokes Cauchy problem.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set
open scoped FastVector

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel
open StableCascade PhysicalRecovery BoundedMild
open _root_.MeasureTheory OAI.Analysis.Calculus.JetBounds
open scoped ContDiff FastLp FastSob

/-- The whole-space conclusion of Paper IV, including its stability under
finite velocity jumps, with prescribed order N of vanishing moments. -/
structure WholeSpaceCenter (ν : ℝ) (N : ℕ) (a : Sobolev 3 R3) : Prop where
  solenoidal : Solenoidal a
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport (a : R3 → R3)
  moments : HasVanishingMoments N a
  jump : Jump.Stable ν (a.toLp ⊤)
  balls : ∃ C > 0, StableInH3 ν C a ∧ StableInSup ν C (a.toLp ⊤) ∧
    StableInL3 ν (a.toLp 3)

/-- Finite-time blowup of the standard maximal bounded mild solution on
the periodic cover. The speed lower bound holds at every positive time
before breakdown. -/
structure PeriodicBlowup (Γ : AddSubgroup R3) (ν T₀ b : ℝ) (u₀ : R3 → R3) : Prop where
  smooth : ContDiff ℝ ∞ u₀
  solenoidal : Solenoidal u₀
  periodic : ∀ g : Γ, Function.Periodic u₀ (g : R3)
  bounded : ∀ k : ℕ, BoundedContDiff k u₀
  evolution : ∃ f : Leb ⊤ R3, u₀ =ᵐ[volume] f ∧
    ∃ T > 0, T ≤ T₀ ∧ lifespan ν f = T ∧
      (∀ t ∈ Ico 0 T, ∀ g : Γ, Function.Periodic (velocity ν f t) (g : R3)) ∧
      (∀ t ∈ Ioo 0 T, ∃ x, b ≤ √(T - t) * ‖velocity ν f t x‖)

/-- Properties of the literal sum of translates, with unchanged data on
the closed ball of radius R. -/
structure BlowupOfPeriodization (Γ : AddSubgroup R3) (ν R T₀ b : ℝ)
    (a : R3 → R3) : Prop extends PeriodicBlowup Γ ν T₀ b (periodize Γ a) where
  hasSum : ∀ x, HasSum (fun g : Γ => a (x - g)) (periodize Γ a x)
  agrees : ∀ x, ‖x‖ ≤ R → periodize Γ a x = a x

/-- First choose a compact whole-space center, a radius containing its
support and a deadline. Then *every* lattice with spacing at least 4R
gives blowup by this deadline, with b depending only on viscosity. -/
def Transfer : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ b > 0, ∀ N : ℕ, ∃ a : Sobolev 3 R3, WholeSpaceCenter ν N a ∧
    ∃ R > 0, (∀ x, R < ‖x‖ → a x = 0) ∧ ∃ T₀ > 0, ∀ Γ : AddSubgroup R3,
      Separated Γ (4 * R) → BlowupOfPeriodization Γ ν R T₀ b a

end OAI.MathematicalPhysics.NavierStokes.Periodization
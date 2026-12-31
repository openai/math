module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.Statement

/-!
# The common initial datum

We specify the whole-space conclusions at the *same* datum used for all
large tori. The physical criterion is phrased on the covering space, so a
periodic velocity can be tested in the existing bounded mild formulation.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set
open scoped FastVector

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel
open StableCascade PhysicalRecovery
open scoped ContDiff FastLp FastSob

/-- In the cascade's original viscosity units, even a trajectory with
a sufficiently small drift cannot run past the common deadline. -/
def PhysicalTest (μ : ℝ) (b : R3 → R3) : Prop :=
  ∃ k : ℕ, ∃ D > 0, ∃ σ > 0, ∀ Γ : AddSubgroup R3, Separated Γ D →
    ∀ life v w, DriftRegular μ k σ life v w → v 0 = periodize Γ b →
      (∀ t : ℝ, 0 ≤ t → t < life → ∀ (g : Γ) x, v t (x - g) = v t x) →
      life ≤ (3 : ℝ)

/-- Dividing the seed by r converts from viscosity ν to viscosity μ. -/
def PeriodicLaunches : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ N : ℕ, ∃ a : Sobolev 3 R3, WholeSpaceCenter ν N a ∧
    ∃ μ > 0, ∃ r > 0, ν = μ * r ∧ PhysicalTest μ (r⁻¹ • (a : R3 → R3))

end OAI.MathematicalPhysics.NavierStokes.Periodization

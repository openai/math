module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Realizes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

/-!
# Restored potentials and the sample ratio
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Common P4 P5 P3.Potential
open Filter Set MeasureTheory

variable (B : Basin) (S : Finset Nat.Primes) (Y : Primary) (E : Euler Nat.Primes)

/-- A restored potential for a real Euler product with negative
root exponent (therefore absolutely converging at every positive sample). -/
structure Restores (σ : ℝ) (P : ℂ → ℝ) : Prop where
  neg : σ < 0
  good : E.Good σ
  real : E.IsReal
  picks : ∃ hs hy, restore E (sectionPotential B S hs Y hy) S =ᵐ[volume] P

/-- Sample ratio: compare positive L-value with regularized potential.
Useful at all positive integer samples n. -/
def ratio (P : ℂ → ℝ) (E : Euler Nat.Primes) (n : ℕ) : ℝ :=
  ‖E.L n‖ / Real.exp (regular P n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Numbers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge

/-!
# Interpolation potential and discrepancy at positive samples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open Common P4 Interpolation

open P5 MeasureTheory CategoryTheory

variable (Y : SampleSeed) (B : Basin) (S : Finset Nat.Primes)

/-- The sets at which we do interpolation. -/
def Here : Prop := Guarded S ∧ Y.Supports S

@[instance_reducible]
def fundamental : Primary :=
  ⟨Y.coeff, by
    cases Y with
    | tate => exact Primary.tate.property
    | ell E => exact E.toGS.primary.property
    | rose => exact Primary.tate.gauss.property⟩

open Classical in
/-- Restoration from this puncture set. Used at `Y.Here S`. -/
def pot : ℂ → ℝ :=
  if h : Guarded S ∧ Entry S Y.fundamental then
    restore Y.euler (sectionPotential B S h.1 Y.fundamental h.2) S else 0

/-- The degree-adjusted ratio at a positive sample, compared to the chosen restored potential. -/
def q : ℕ → ℝ :=
  fun n => ratio (Y.pot B S) Y.euler n * Real.exp (Y.w n * B.degree (GS.Gm ℚ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

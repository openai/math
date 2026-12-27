module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato

/-!
Two-variable input for cyclotomic specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Filter

variable {p : Primes}

/-- Family specialising to a zeta class with scalar denominator.

When vertical information is needed we require also vertical Drift
hypotheses and unit denominator. -/
def Jacket (E : EC ℚ) (τ : Branch p) (vertical : Prop) : Prop :=
  ∃ S, ∃ y : E.cofShape → ℤ, ∃ b : ℤ_[p], ∃ σ z,
    ∃ d : Drift S τ σ (fun i => (y i : ℤ_[p])) z,
      (vertical → IsUnit b ∧ d.Vertical) ∧
      E.fare p (wind τ) S = 1 ∧
      pushM PowerSeries.constantCoeff σ = E.gear p (wind τ) ∧
      E.Kato S τ y b (fun g i => PowerSeries.constantCoeff (z g i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

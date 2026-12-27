module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ledger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Pay

/-!
# Local payments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

/-- The determinant divisibility at one prime, for any support. -/
def Dividend (E : EC ℚ) (τ : Branch p) (v : Ideal (Λ p)) [v.IsPrime] : Prop :=
  ∀ S ⦃y b z D⦄, E.Kato S τ y b z → Model S (E.gear p (wind τ)) D →
    Pay v.primeCompl (wedge (E.columns S τ y z)) D.psi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

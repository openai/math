module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Claim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.JunctionLarge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Endgame

/-!
# Independent proof for large primes
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Brand Length Filter
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

public theorem large_claim (E : EC ℚ) :
    ∀ᶠ p in cofinite, ∀ {S : Finset Primes} {τ : Branch p} {y b z}
      (h : E.Kato S τ y b z), Claim h := by
  exact claim_large E (E.large_determinant.mono (fun _ hp _ _ _ _ _ h _ => hp h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

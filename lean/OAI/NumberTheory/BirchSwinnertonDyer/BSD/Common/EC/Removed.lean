module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ledger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Exception
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Reflection

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology _root_.Matrix

/-- The would-be exceptional horizontal pole is removable by the weight-one
result applied to a quadratic twist; no use of horizontal divisibility here. -/
public theorem removed_using {E : EC ℚ} {p : Primes} {S : Finset Primes} {τ : Branch p}
    (weight_one : ∀ (A : EC ℚ) b z y D, A.Kato S (1 : Branch p) y b z →
        Model S (A.gear p (wind 1)) D →
      ∃ c, weight p 1 c ≠ 0 ∧ ∃ h, D.Credit (A.columns S 1 y (c • z)) h)
    {b z y D} (hz : E.Kato S τ y b z) (hd : Model S (E.gear p (wind τ)) D)
    (q : Ideal (Λ p)) (iq : q.IsPrime) (hp : (p.val:Λ p) ∉ q) (he : hz.eligible.Except τ q) :
    ∃ c, c ∉ q ∧ ∃ h, D.Credit (E.columns S τ y (c • z)) h := by
    obtain ⟨A,T,hn,ht⟩ := exception_tilt he hp
    obtain ⟨k,_,hz',Δ,hΔ,pull⟩ := T.reflect hn hz hd
    obtain ⟨c,hc,r,hr⟩ := weight_one A _ _ _ Δ hz' hΔ
    refine ⟨_,fun h => hc ?_,_,pull c r hr⟩
    simpa using ht _ h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

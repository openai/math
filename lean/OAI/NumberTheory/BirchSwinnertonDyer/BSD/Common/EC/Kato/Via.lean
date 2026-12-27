module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt.Transport

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 Patch Brand CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology _root_.Matrix

/-- Isogeny transport: denominator scales by index on the complementary Betti line
(specified uniquely by pairing both vanes against arbitrary vectors). -/
public theorem Kato.isogeny {p : Primes} {τ : Branch p} {A E : EC ℚ}
    {S y b z} (h : A.Kato S τ y b z) (u : A.toGS ⟶ E.toGS)
    (hu : GS.IsIsogeny u) {y'} (hy : E.Vane (sign τ) y') :
    ∃ k : ℤ_[p], (∀ v : A.cofShape → ℤ_[p],
        E.brace (fun i => (y' i : ℤ_[p])) (u.cof.matrix.castInt _ *ᵥ v) =
          k * A.brace (fun i => (y i : ℤ_[p])) v) ∧
      E.Kato S τ y' (k * b) (fun g => u.cof.matrix.castInt _ *ᵥ z g) := by
    obtain ⟨T,m,f⟩ := Tilt.rat τ u hu
    rw [← m]
    obtain ⟨L⟩ := T.exists_link h.vane hy
    refine ⟨L.k,L.rule ℤ_[p],?_⟩
    convert T.kato L h using 1
    funext g
    rw [Tilt.push,show T.f ∘ z g = z g by exact funext fun _ => f _]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.KummerMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AwayInputImpl

/-!
# Local Kummer facts away from the coefficient prime

Transport from the Selmer APIs to coefficient coordinates.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix Filter

namespace BSD.Common.GS

open P4

variable (Y : GS ℚ) [Y.IsSemiAV] (p ℓ : Nat.Primes)

lemma cof_fixed_zero (v : (Y.cof.atPrime p ℓ).V)
    (hv : ∀ g, (Y.cof.atPrime p ℓ).V.ρ g v = v) : v = 0 := by
  exact Y.impl_cof_fixed_zero p ℓ v hv

lemma cof_split (hne : ℓ ≠ p) (x : Y.boundedOver ℚ_[p])
    (c : GalAbs ℚ_[p] → (Y.cof.atPrime p ℓ).toCRep)
    (hc : Y.IsKummerLoc ℓ (L := ℚ_[p]) (ratPlace p).prolong x.val
      (fun g => Y.tateCofEquiv ℓ (c g))) :
    ∃ v : (Y.cof.atPrime p ℓ).V, ∀ g,
      (fun i => (c g i : ℚ_[ℓ])) = (Y.cof.atPrime p ℓ).V.ρ g v - v := by
  exact Y.impl_cof_split p ℓ hne x c hc

lemma cof_split_int :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ x : Y.boundedOver ℚ_[p],
      ∀ c : GalAbs ℚ_[p] → (Y.cof.atPrime p ℓ).toCRep,
      Y.IsKummerLoc ℓ (L := ℚ_[p]) (ratPlace p).prolong x.val
        (fun g => Y.tateCofEquiv ℓ (c g)) →
      ∃ v, ∀ g, c g = (Y.cof.atPrime p ℓ).toCRep.ρ g v - v := by
  exact Y.impl_cof_split_int p

lemma cof_fixed_mod {a : Shape} (M : OneMotive Y a) :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ n (v : M.shape → ZMod (ℓ.val ^ n)), M.proj v = 0 →
      (∀ g, ((M.cof.atPrime p ℓ).act g).map (PadicInt.toZModPow n) *ᵥ v = v) → v = 0 := by
  exact Y.impl_cof_fixed_mod p M

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer

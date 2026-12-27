module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.CohomPlaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Pin

/-!
# Calibration sample in internal terms
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Nat (Primes)
open Common CRep BSDSpec.Kato

def Fixture (E : EC ℚ) (p : Primes)
    (v : Galois ℚ_[p] → E.cofShape → ℤ_[p]) (s : ℚ_[p]) : Prop :=
  s ≠ 0 ∧ ∃ (x : E.boundedOver ℚ_[p]) (z : (E.cof.over p (placesQ.ι p)).toCRep.Z1),
    s = E.readingOver ℚ_[p] (E.padicLogOver ℚ_[p] x) ∧
    E.kummerCofZ p (placesQ.ι p) x.val = H1.mk z ∧ v = z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

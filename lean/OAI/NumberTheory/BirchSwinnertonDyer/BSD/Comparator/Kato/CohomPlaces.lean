module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Cohom

/-!
# Places data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
open Nat (Primes)
open BSDSpec.Kato
open scoped PowerSeries.WithPiTopology

/-- Canonical prolongations. -/
def placesQ : BSDSpec.Kato.Places where
  ιInf := qbarComplex.toRingHom
  c := qbarConj
  conjugation := qbarComplex_qbarConj
  ι q := (ratPlace q).prolong.toRingHom
  loc q := (ratPlace q).loc
  restriction q := (Place.finite (ratPlace q)).loc_apply

lemma inertia_iff (q : Primes) (g : Galois ℚ_[q]) :
    Inertia q g ↔ g ∈ localInertia ℚ_[q] := Iff.rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Series
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Period

/-!
# Accessor for the implementation of the period column
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
open Common Hodge Disk

lemma period_eq {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : LocalRep p ι) (j : ℤ) (B : MIso ι ι (Mer p))
    {R : Type} [CommRing R] (f : AInf p →+* R) :
    X.period j B f = X.periodImpl j B f := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

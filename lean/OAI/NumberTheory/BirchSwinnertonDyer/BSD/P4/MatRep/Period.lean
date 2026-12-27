module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Series


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

open BSD.Common BSD.Common.Hodge Disk
open scoped _root_.Matrix

variable {p : Nat.Primes} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {R S : Type} [CommRing R] [CommRing S]

/-- Space of crystalline periods. -/
abbrev DC (X : LocalRep p ι) := Cris (base p) X.V

/-- Period column at nilpotent z, in frame coordinates. -/
@[no_expose] noncomputable def period (X : LocalRep p ι) (j : ℤ) (B : MIso ι ι (Mer p))
    (f : AInf p →+* R) : X.DC →+ (ι → R) := by
  exact X.periodImpl j B f

/-- Integral representative to order n. -/
structure Represents (X : LocalRep p ι) (j : ℤ) (B : MIso ι ι (Mer p))
    (n : ℕ) (v : X.DC) (a : ι → AInf p) : Prop where
  isFrame : X.IsFrame j B
  eq {R : Type} [CommRing R] (f : AInf p →+* R) (hp : IsUnit (p : R))
    (hz : f (AInf.z p) ^ n = 0) : f ∘ a = X.period j B f v
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

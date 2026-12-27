module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertLamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LampEta

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]

noncomputable def lamp (S : Sense R p I) (x : Wrd I) : S.Lamp x := by
  exact S.etaLamp x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

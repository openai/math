module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LampEta
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LampAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.LampAPI

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2
variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]

theorem lamp_eq (S : Sense R p I) (x : Wrd I) :
    S.lamp x = S.etaLamp x := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

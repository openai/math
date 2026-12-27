module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BreezeCore
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WindBreeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WindBreeze

/-! Access the unary sensor comparison through its txn chain. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2

public theorem breeze_eq {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit) :
    S.breeze = S.breezeCore := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

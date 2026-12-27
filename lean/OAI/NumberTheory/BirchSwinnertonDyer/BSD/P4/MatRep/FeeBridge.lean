module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DiskTransport
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Fee

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

public lemma fee_eq {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : LocalRep p ι) : X.fee = X.edgeFeePack.val := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep

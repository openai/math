module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.FleetArchive

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

public lemma analyticAdd_eq (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    analyticAdd B S hs = (shortFleet B S hs).register := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Circuit

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
open OpenPort

theorem analyticLiftAdd_eq {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S) :
    analyticLiftAdd d S hs = record d (shortFleet B S hs) := by
  rfl

theorem starsLift_eq {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (U : Entries S) :
    starsLift d S hs U = array d S hs U := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

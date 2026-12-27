module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Data
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Construction

/-! Implementation boundary for the edge rings. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile

/-- The system of edge rings. -/
public noncomputable def system (p : Nat.Primes) : RingData p :=
  (Cyc.package p).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile

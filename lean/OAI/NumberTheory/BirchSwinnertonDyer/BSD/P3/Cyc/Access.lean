module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Construction
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.System

/-! Accessor for the limit structure (private import in the upstream wrapper). -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc

private theorem system_eq (p : Nat.Primes) : EdgeProfile.system p = (package p).1 := by
  rfl

public noncomputable def presents (p : Nat.Primes) :
    Presents (EdgeProfile.system p) :=
  Eq.mpr (congrArg Presents (system_eq p)) (package p).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc

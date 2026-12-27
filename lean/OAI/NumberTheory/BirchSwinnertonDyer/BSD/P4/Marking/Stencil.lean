module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pigment
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Mixing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Mixing

/-! Bleach accessor. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public theorem BSD.P4.Marking.bleach_pigment {Y} (B : BSD.P4.Marking Y) (C : BSD.P4.Context) (p : Nat.Primes) :
    B.bleach C p = B.pigment C p := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer

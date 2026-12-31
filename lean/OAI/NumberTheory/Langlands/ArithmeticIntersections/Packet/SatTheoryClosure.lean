module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatAux.SatProof

/-!
# Closure of `SatTheory`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Target. -/
theorem satTheory : SatTheory := SatAux.prove_sat

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

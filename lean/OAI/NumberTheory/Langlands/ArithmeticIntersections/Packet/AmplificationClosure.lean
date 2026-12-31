module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Amplification
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure

/-!
# Closure of `Amplification`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Target. -/
theorem amplification [Zoom] : Amplification := Replay.amplification replayer

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

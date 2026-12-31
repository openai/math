module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayFoil

/-!
# Replay closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

opaque replayer [Zoom] (S : Space) (k : ℕ) : Replay S k := by
  exact Side.frames.replay

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Prep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PreForum.CalibrateLength

/-!
# Interpolation closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem prepTheory : PrepTheory := by
  constructor
  intro G _ _ _ _ _ _ _ _ S T w u
  refine ⟨T.slot_sup, fun p f => ?_⟩
  obtain ⟨c, h⟩ := PreForum.calibrate (u p)
  exact h.length w f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

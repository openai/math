module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ArrowTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DetectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene.ExtendsClosure

/-!
# Closure of ArrowTheory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Target. -/
theorem arrowTheory : ArrowTheory := by
  let := detection
  exact ⟨fun _ => Slots.arrowLaws Slots.Scene.extends_all⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

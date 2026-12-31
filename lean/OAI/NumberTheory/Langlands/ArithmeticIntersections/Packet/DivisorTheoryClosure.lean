module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorValue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene.SlideClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SecantTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ArrowTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure

/-!
# Closure of `DivisorTheory`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Target. -/
theorem divisorTheory : DivisorTheory := by
  let := arrowTheory
  let := zoomExists
  let := zoomGeometry
  let := secantTheory
  exact ⟨fun _ => Slots.mkDivisorLaws Slots.Scene.slide⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

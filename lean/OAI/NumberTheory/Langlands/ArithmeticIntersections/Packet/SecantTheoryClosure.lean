module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SecantTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ArrowTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SecantAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene.SlideClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene.CLayerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene.SynthClosure

/-!
# Closure of SecantTheory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Target. -/
theorem secantTheory [Zoom] [ZoomGeometry] : SecantTheory := by
  let := arrowTheory
  exact ⟨fun _ => Slots.mkSecantLaws Slots.Scene.cLayer Slots.Scene.synth Slots.Scene.slide⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

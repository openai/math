module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FaceTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.FaceMain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.StationsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SecantTheoryClosure

/-!
# Closure of `FaceTheory`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Target. -/
theorem faceTheory [Zoom] [ZoomGeometry] : FaceTheory := by
  let := divisorTheory
  let := secantTheory
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ S A
  let := replayer S 1
  exact Slots.mkFaceLaws Slots.Scene.stations

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

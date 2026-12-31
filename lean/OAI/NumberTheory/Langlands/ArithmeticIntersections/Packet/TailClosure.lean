module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SecantTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.GainClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.GainResults

/-!
# Tail secants
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem tailTheory : TailTheory := by
  have := zoomExists
  have := zoomGeometry
  have := secantTheory
  have := divisorTheory
  have := gainTheory
  exact GainTheory.tailTheory

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

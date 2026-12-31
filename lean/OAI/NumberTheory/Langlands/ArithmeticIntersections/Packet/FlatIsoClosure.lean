module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FlatIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DetectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FlatLift

/-!
# Fresh packet isomorphism
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem flatIso : FlatIso := by
  have := satTheory
  have := detection
  exact flatIso_of_detection

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

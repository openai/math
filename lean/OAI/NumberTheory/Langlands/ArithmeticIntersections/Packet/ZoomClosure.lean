module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomSpace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomExist
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Closure of `Zoom`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Target. -/
theorem zoomExists : Zoom := ZoomExist.exists_zoom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DeltaTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaStitch

/-!
# Closure of `DeltaTheory`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Target. -/
theorem deltaTheory [Zoom] [ZoomGeometry] : DeltaTheory := by
  exact ⟨fun h _ _ d hp hq => h.deltaLaws' d hp hq⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

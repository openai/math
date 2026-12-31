module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SubslotLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Stations.Subslot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.StationsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.VisibilityClosure

/-! # The subslot law for scenes. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S}
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι] [A.DivisorAlgebra]

theorem Scene.subslotLaw (h : A.Scene) : A.SubslotLaw := by
  let := zoomExists
  let := zoomGeometry
  let := replayer S 1
  let := divisorTheory
  let := lensVisibility
  intro D B le
  obtain ⟨X,l,e⟩ := h.stations.subslot_inf D B
  exact ⟨X,l,e.trans (inf_of_le_right le)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots

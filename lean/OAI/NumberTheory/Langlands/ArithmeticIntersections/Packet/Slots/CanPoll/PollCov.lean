module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Poll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Draw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Seam.KneeSeed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Comparable.MenuComparable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BandBasic

/-!
# Poll data imply covariance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots

theorem CanPoll.covariant [Infinite ι] [T2Space G] [SecondCountableTopology G]
    {A : Slots G ι S} (h : A.CanPoll) : A.Covariant := by
  refine Comparable.covariant ⟨h.mds, h.mobile, ?_⟩
  intro p q sep z
  obtain ⟨s⟩ := h.poll sep (Band.thin z) (fun _ => univ) (fun _ => infinite_univ)
  exact ⟨_, _, _, _, Band.thin z, (fun a => A.draw p.chart q.chart (s.votes a)), inferInstance,
    (fun _ => h.mobile.supports_draw p.chart q.chart _), ⟨s.seed.law, fun _ => A.has_draw ..⟩⟩

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

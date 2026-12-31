module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForumUL
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PullFee
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForumFee

/-!
# Strong fee estimates pull back from an ultrapower
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable {ι I : Type} [LinearOrder ι] {S R : Space} {U : UFrame I}
  [RankQuotients.{0}]

theorem Forum.strong_of_ul (T : Forum G ι S) (Q : Space.UL U (fun _ => S) R)
    (h : (T.ul Q).Strong) : T.Strong := by
  refine T.strong_of_pull_fee (T.ul Q) rfl ?_ h
  intro j
  refine ⟨j, ?_⟩
  intro p f _
  rw [ul_slot, ul_gauge]
  intro Y hy d hd
  exact Q.pull_fee (T.gauge j) hy hd

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

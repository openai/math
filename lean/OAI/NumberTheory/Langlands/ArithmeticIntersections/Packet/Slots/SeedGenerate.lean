module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeedCov
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuGeneration
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotSpan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMap
import OAI.NumberTheory.Langlands.CutMapMore

/-!
# Generation from seed estimates and indiscernibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {ι : Type} [LinearOrder ι]

namespace Slots

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem menu_indisc {S : RankPP Mat} {A : Slots G ι S} (h : UnitIndisc S A.core) :
    A.MenuIndisc := by
  intro κ _ _ i j hi hj υ _ P Q X Y
  obtain ⟨T, B, f, g, u, v⟩ := exists_reindex_span h hi hj
  rw [u, v, ← map_menu, ← map_box, ← map_menu, ← map_box,
    Ivl.size_map_of (φ := .id ℝ) f.len_app, Ivl.size_map_of (φ := .id ℝ) g.len_app]

theorem Seeded.generated [T2Space G] [SecondCountableTopology G] [Nonempty ι]
    {S : Space} {A : Slots G ι S} (s : A.Seeded) (h : UnitIndisc S A.core) :
    A.Generated :=
  ⟨s.mds, s.mobile, fun e f _ hE => MenuIndisc.generate (menu_indisc h) s.covariant e hE f⟩

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

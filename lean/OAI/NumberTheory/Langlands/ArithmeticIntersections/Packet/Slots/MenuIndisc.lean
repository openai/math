module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuCovariance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotSpan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMap
import OAI.NumberTheory.Langlands.CutMapMore

/-!
# Menu indiscernibility from PP-term indiscernibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
variable {G ι κ υ : Type} [TopologicalSpace G] [MeasurableSpace G]

namespace Slots

variable {S T : RankPP Mat}

private theorem size_menu_map (A : Slots G ι S) (e : S.Emb T)
    (P Q : Chart G ι) [Fintype υ] (X Y : υ → MP G ι) :
    ((A.map e.toHom).box P Q).size ((A.map e.toHom).menu P Q X Y) =
      (A.box P Q).size (A.menu P Q X Y) := by
  rw [← map_box, ← map_menu]
  exact Ivl.size_map_of (φ := AddMonoidHom.id _) e.len_app ..

theorem menuIndisc [LinearOrder ι] {A : Slots G ι S}
    (h : UnitIndisc S A.core) : A.MenuIndisc := by
  intro κ _ _ i j hi hj υ _ P Q X Y
  obtain ⟨U, B, f, g, hai, haj⟩ := exists_reindex_span h hi hj
  rw [hai, haj, size_menu_map, size_menu_map]

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

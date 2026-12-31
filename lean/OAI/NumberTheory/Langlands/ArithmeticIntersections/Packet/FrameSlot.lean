module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameAxis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameWrap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView

/-!
# Axial frame of a chart
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Cut
variable {S : PP Mat}

namespace Pack

variable (p : Pack)

instance : NeZero p.width := ⟨p.width_pos.ne'⟩

/-- The frame corresponding to the width of a parent packet. -/
def axial : FrameSum S (Fin p.width) :=
  FrameSum.axial (fun i => p.key i) p.keys

theorem range_key : Set.range (fun i : Fin p.width => p.key i) = p.keys := by
  ext
  simp [p.mem_keys, Fin.exists_iff]

theorem good_axial :
    (p.axial (S := S)).Good (axis p.keys).ivl (fun _ => Ivl.unit) :=
  FrameSum.good_axial p.range_key (p.key_injective.comp Fin.val_injective)

theorem zip_axial_place (X : S.pred Mat.one) :
    p.axial.zip (fun _ => place (.single 0) X) = copies p.keys X :=
  FrameSum.zip_axial_place p.range_key X

end Pack

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable (A : Slots G ι S) (P : Chart G ι) (f : MP G ι)

/-- Display the chart object as a direct sum of copies of its normalized version. -/
def axisSum : FrameSum S (Fin P.pack.width) :=
  P.pack.axial.wrap fun _ => A.unitObj P

theorem axial_zipIvl :
    P.pack.axial.zipIvl (fun _ => A.unitObj P) = A.obj P :=
  Ivl.ext (P.pack.zip_axial_place _) P.pack.good_axial.zip_hi

theorem axial_zip_slot :
    P.pack.axial.zip (fun _ => A.unitSlot P f) = A.slot P f :=
  P.pack.zip_axial_place _

theorem unitObj_isQuot : (A.unitObj P).IsQuot Ivl.unit := ⟨bot_le, rfl⟩

theorem good_axisSum : (A.axisSum P).Good (A.obj P) (fun _ => A.unitObj P) := by
  rw [← A.axial_zipIvl]
  exact P.pack.good_axial.wrap fun _ => (A.unitObj_isQuot P).within

theorem axisSum_zip_slot (h : (A.unitObj P).Has (A.unitSlot P f)) :
    (A.axisSum P).zip (fun _ => A.unitSlot P f) = A.slot P f :=
  (P.pack.good_axial.zip_wrap (fun _ => (A.unitObj_isQuot P).within) (fun _ => h)).trans
    (A.axial_zip_slot P f)

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutMapSpan

/-!
# Mapping slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
variable {G ι κ υ : Type} [TopologicalSpace G] [MeasurableSpace G]

@[simp] theorem Cut.map_copies {S T : PP Mat} (e : S.Hom T) (K : Finset Key)
    (X : S.pred Mat.one) :
    (Cut.copies K X).map e = Cut.copies K (e X) := by simp [Cut.copies]

namespace Slots

section
variable {S T : PP Mat} (A : Slots G ι S) (e : S.Hom T)
    (P Q : Chart G ι) (X Y : MP G ι)

@[simp] theorem map_atPack (p) :
    (A.atPack p X).map e = (A.map e).atPack p X :=
  Cut.map_copies ..

@[simp] theorem map_obj :
    (A.obj P).map e = (A.map e).obj P :=
  Ivl.ext (A.map_atPack e ..) (Cut.map_axis ..)

@[simp] theorem map_unitObj :
    (A.unitObj P).map e = (A.map e).unitObj P :=
  Ivl.ext (Cut.map_place ..) (Cut.map_unit ..)

@[simp] theorem map_box :
    (A.box P Q).map e = (A.map e).box P Q := by simp [box]

@[simp] theorem map_obj_lo :
    (A.obj P).lo.map e = ((A.map e).obj P).lo :=
  congrArg Ivl.lo (A.map_obj e ..)

@[simp] theorem map_obj_hi :
    (A.obj P).hi.map e = ((A.map e).obj P).hi :=
  congrArg Ivl.hi (A.map_obj e ..)

@[simp] theorem map_unitObj_lo :
    (A.unitObj P).lo.map e = ((A.map e).unitObj P).lo :=
  congrArg Ivl.lo (A.map_unitObj e ..)

@[simp] theorem map_unitObj_hi :
    (A.unitObj P).hi.map e = ((A.map e).unitObj P).hi :=
  congrArg Ivl.hi (A.map_unitObj e ..)

@[simp] theorem map_box_lo :
    (A.box P Q).lo.map e = ((A.map e).box P Q).lo :=
  congrArg Ivl.lo (A.map_box e ..)

@[simp] theorem map_box_hi :
    (A.box P Q).hi.map e = ((A.map e).box P Q).hi :=
  congrArg Ivl.hi (A.map_box e ..)

@[simp] theorem map_slot :
    (A.slot P X).map e = (A.map e).slot P X :=
  A.map_obj_lo e _

@[simp] theorem map_proj :
    (A.proj P X).map e = (A.map e).proj P X := by simp [proj]

@[simp] theorem map_unitSlot :
    (A.unitSlot P X).map e = (A.map e).unitSlot P X :=
  A.map_unitObj_lo e _

@[simp] theorem map_rect :
    (A.rect P Q X Y).map e = (A.map e).rect P Q X Y := by simp [rect]

@[simp] theorem map_menu [Fintype κ] (X Y : κ → MP G ι) :
    (A.menu P Q X Y).map e = (A.map e).menu P Q X Y := by simp [menu]

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

@[simp] theorem map_tile (i s t) :
    (A.tile P Q i s t).map e = (A.map e).tile P Q i s t :=
  A.map_rect e ..

@[simp] theorem map_sampler [Fintype κ] (i : κ → ι) (s t) :
    (A.sampler P Q i s t).map e = (A.map e).sampler P Q i s t :=
  A.map_menu e ..

end

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S T : RankPP Mat} [S.Complete] (A : Slots G ι S) {e : S.Hom T}

theorem map_triOn (c : Continuous (Cut.map e)) (P Q f E) :
    (A.triOn P Q f E).map e = (A.map e).triOn P Q f E := by
  unfold triOn
  rw [Cut.map_sup, Cut.map_span c]
  · simp only [map_box_lo, map_tile]
  · refine ⟨(A.box P Q).hi, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (A.has_tile ..).2

theorem map_tri (c : Continuous (Cut.map e)) (P Q f) :
    (A.tri P Q f).map e = (A.map e).tri P Q f :=
  A.map_triOn c ..

theorem map_kernel (c : Continuous (Cut.map e)) (P Q f X Y) :
    (A.kernel P Q f X Y).map e = (A.map e).kernel P Q f X Y := by
  simp only [kernel, Cut.map_inf, A.map_tri c, map_box_lo]

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

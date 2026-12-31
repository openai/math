module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic

/-!
# Horizontal action on triangles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}

/-- Horizontal action on P-axis apart from Q. -/
structure Act (A : Slots G ι S) (Q P R : Chart G ι) (a : Cut S) : Prop where
  gen : A.Generated
  horiz : A.Horizontal P R a
  dp : Apart Q P
  dr : Apart Q R
  da : Apart Q a

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
abbrev auxBox (A : Slots G ι S) (Q P R : Chart G ι) (a : Cut S) :=
  (A.obj P).wk (A.obj R) a (A.obj Q)

namespace Act

variable (h : A.Act Q P R a)
include h

lemma mob : A.Mobile := h.gen.mobile

lemma seq (g : A.Act Q R T b) : A.Act Q P T (a ≫ₖ b) :=
  ⟨h.gen,h.horiz.seq g.horiz,h.dp,g.dr,h.da.seqK g.da⟩

lemma cut (F) : A.Act (Q.cut F) P R a :=
  ⟨h.gen,h.horiz,(Chart.cut_apart F).mpr h.dp,(Chart.cut_apart F).mpr h.dr,
    (Chart.cut_apart F).mpr h.da⟩

lemma dp' : Apart (A.obj Q) (A.obj P) :=
  h.mob.apart_obj (h.mob.apart_obj h.dp.symm).symm
lemma dr' : Apart (A.obj Q) (A.obj R) :=
  h.mob.apart_obj (h.mob.apart_obj h.dr.symm).symm
lemma da' : Apart (A.obj Q) a := (h.mob.apart_obj h.da.symm).symm

lemma hom : (A.auxBox Q P R a).Hom (A.box P Q) (A.box R Q) :=
  h.horiz.hom.wk (A.bare_obj _) h.dp' h.dr' h.da'

lemma ker : (A.auxBox Q P R a).ker = (A.obj P).cyl (A.obj Q) a.ker :=
  h.horiz.hom.rel.ker_wk (A.bare_obj _) h.dp' h.dr' h.da'

lemma image_rect (X Y) :
    (A.auxBox Q P R a).image (A.rect P Q X Y) =
      (A.obj R).rect (A.obj Q) (a.image (A.slot P X)) (A.slot Q Y) := by
  have d {α : Type} [MulAction Sym α] {z : α} (dz : Apart Q z) :
      Apart (A.obj Q, A.slot Q Y) z :=
    ((h.mob.apart_obj dz.symm).prod (h.mob.apart_slot dz.symm Y)).symm
  exact h.horiz.hom.image_rect (h.gen.mds.has_slot _ _) (h.gen.mds.has_slot _ _) (A.bare_obj _)
    (d (h.mob.apart_obj h.dp)) (d (h.mob.apart_obj h.dr)) (d h.da)
    (d (h.mob.apart_slot h.dp X))

lemma tri_le (f) : (A.auxBox Q P R a).image (A.tri P Q f) ≤ A.tri R Q f := by
  have hp := A.has_tri P Q f
  have hr := A.has_tri R Q f
  rw [h.hom.image_le_iff hp hr,A.tri_le]
  refine ⟨(h.hom.rel.rev.has_image _).1, ?_⟩
  intro i s t ht
  rw [← h.hom.image_le_iff (A.has_tile ..) hr, tile, h.image_rect]
  exact le_trans (Ivl.rect_mono _ _ (h.horiz.slot_le _) le_rfl) (A.tile_le_tri _ _ i ht)

lemma tri_eq (g : A.Good P R a) (f) :
    (A.auxBox Q P R a).image (A.tri P Q f) = A.tri R Q f := by
  refine le_antisymm (h.tri_le f) ?_
  rw [← h.gen.generate (Chart.apart_iff.mp h.dr.symm) f g.infinite, A.triOn_le]
  refine ⟨(h.hom.rel.has_image _).1, ?_⟩
  intro i hi s t ht
  have e : (A.auxBox Q P R a).image (A.tile P Q i s t) = A.tile R Q i s t := by
    rw [tile,h.image_rect,hi _]; rfl
  rw [← e]
  exact Cut.image_mono le_rfl (A.tile_le_tri _ _ i ht)

end Act

lemma Good.size_ker (g : A.Good P R a) (h : A.Seams)
    (dp : P.wire ≠ Q.wire) (dr : R.wire ≠ Q.wire) (da : Apart a Q) (f : Profile G) :
    (A.box P Q).size (A.tri P Q f ⊓ (A.obj P).cyl (A.obj Q) a.ker) =
      A.number f P.width Q.width - A.number f R.width Q.width := by
  have s : A.Act Q P R a := ⟨h.toGenerated,g.horizontal,
    Chart.apart_iff.mpr dp.symm,Chart.apart_iff.mpr dr.symm,da.symm⟩
  rw [← h.size dp,← h.size dr,← s.tri_eq g,s.hom.size_image (A.has_tri ..),s.ker]
  simp

lemma Divisor.cost [Nonempty ι] [A.DetectionLaws] (D : A.Divisor) (h : A.Scene)
    (dp : P.wire ≠ Q.wire) (hp : D.deg < P.width) (f : Profile G) :
    (A.box P Q).size (A.tri P Q f ⊓ (A.obj P).cyl (A.obj Q) (D P)) =
      A.number f P.width Q.width - A.number f (P.width - D.deg) Q.width := by
  obtain ⟨R,e,d⟩ := (Local.singleton Q.wire).exists_width G ι (P.width - D.deg)
  have d : R.wire ≠ Q.wire := d
  obtain ⟨a,g,da⟩ := D.fresh_rep_to h (Chart.apart_iff.mpr dp.symm)
    (Chart.apart_iff.mpr d.symm) e (e.symm ▸ sub_pos.mpr hp)
  rw [← g.ker,← e]
  exact g.good.size_ker h.toSeams dp d da.symm _

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

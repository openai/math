module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaPitch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DeltaTheory

/-!
# Stitching identities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {F X : MP G ι}

namespace Seams

open Langlands

variable (h : A.Seams) (d : P.wire ≠ Q.wire) (hp : 0 < P.width) (hq : 0 < Q.width)
include h d hp hq

lemma stitch [Infinite ι] (e : F.mass = Q.width) (l : F.mass < P.width) :
    A.StitchLaws P Q F := by
  have dp := Chart.apart_iff.mpr d.symm
  have j : Cut.Junction _ _ _ _ _ := ⟨h.epic_pitch d hp hq e,h.epic_clip 1 dp F,by
    rw [h.ker_clip 1 dp F]
    exact (h.mds.fold_ker_pitch hp hq e).uniq h d hp hq (h.mds.fold_deltaSlot hq l)⟩
  have preim (X : MP G ι) (hx : X.mass < (P.cut F).width) :
      (A.pitch 1 P Q F).rev.image ((A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X)) =
      (A.clip 1 P Q F).rev.image (A.deltaSlot 1 (P.cut F) Q X) := by
    rw [h.preimage_clip 1 dp]
    rw [Chart.width_cut] at hx
    exact Fold.uniq h d hp hq (h.mds.fold_pitch hq e (by linarith))
      (h.mds.fold_deltaSlot hq (by rw [MP.mass_add]; linarith))
  refine ⟨j,preim _,fun {X} hx => ?_⟩
  rw [Slots.stitch,Cut.image_seq,preim X hx,j.right.image_rev_image (A.has_deltaSlot ..)]

lemma theta (e : F.mass = Q.width) (e' : F.mass = P.width) :
    A.ThetaLaws P Q F := by
  have b := h.epic_pitch d.symm hq hp e'
  rw [A.delta_comm] at b
  have j : Cut.Junction _ _ _ _ _ :=
    ⟨h.epic_pitch d hp hq e,b,Fold.uniq h d hp hq (h.mds.fold_ker_pitch hp hq e)
      (h.mds.fold_ker_pitch hq hp e').symm⟩
  have preim (X : MP G ι) :
      (A.pitch 1 P Q F).rev.image ((A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X)) =
      (A.pitch 1 Q P F).rev.image ((A.obj Q).ampSub (A.zTab 1 P F) (A.slot Q X)) := by
    rcases lt_or_ge X.mass P.width with hx|hx
    · exact Fold.uniq h d hp hq (h.mds.fold_pitch hq e hx)
        (h.mds.fold_pitch hp e' (by linarith)).symm
    rw [(h.mds.slot_full _).mpr hx,(h.mds.slot_full _).mpr (by linarith),Ivl.ampSub_hi,Ivl.ampSub_hi,
      j.left.rel.rev.image_hi,j.right.rel.rev.image_hi,Cut.ran_rev,Cut.ran_rev,
      j.left.hom.dom,j.right.hom.dom]
  refine ⟨j,preim,fun X => ?_⟩
  rw [Slots.theta,Cut.image_seq,preim,j.right.image_rev_image ((h.mds.has_slot ..).ampSub _)]

lemma deltaLaws' [Infinite ι] : A.DeltaLaws P Q where
  rank := h.rk_delta d hp hq
  slot_size := h.size_deltaSlot d hq
  slot_comm := h.deltaSlot_comm d
  epic_pitch := h.epic_pitch d hp hq
  stitch := h.stitch d hp hq
  theta := h.theta d hp hq

end Seams

lemma Act.stitch_left (h : A.Act Q P R a) (s : A.StitchLaws P Q F)
    (t : A.StitchLaws R Q F) :
    (A.obj P).ampRel (A.obj R) (A.zTab 1 Q F) a ≫ₖ A.stitch R Q F =
    A.stitch P Q F ≫ₖ A.deltaAct 1 (P.cut F) Q (R.cut F) (A.res R F a) :=
  (s.junction.sq t.junction (h.pitch_left 1 F).symm (h.clip_left 1 F).symm
    ((h.mob.tab ..).hom h).rel ((h.res F).subaction 1).hom.rel).symm

lemma Generated.stitch_pitch (h : A.Generated) (dp : Apart Q P) (s : A.StitchLaws P Q F) :
    A.stitch P Q F ≫ₖ A.pitch 1 (P.cut F) Q F =
    (A.obj P).ampRel (A.obj (P.cut F)) (A.zTab 1 Q F) (A.proj P F) := by
  rw [stitch,Cut.seq_assoc,clip,(h.act_proj dp F).pitch_left,s.junction.left.rev_seq_self_assoc]
  exact ((h.mobile.tab ..).hom (h.act_proj dp F)).rel

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

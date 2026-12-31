module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.HorizontalMDS

/-!
# Pitch and clipping
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable (k : ℕ)

section
omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry]

lemma Generated.act_proj (h : A.Generated) (dp : Apart Q P) (F) :
    A.Act Q P (P.cut F) (A.proj P F) :=
  let d := ((Chart.cut_apart F).mpr dp.symm).symm
  ⟨h,h.mds.horizontal_proj ..,dp,d,(h.mobile.apart_obj d).identK⟩

lemma Act.res (h : A.Act Q P R a) (F) :
    A.Act Q (P.cut F) (R.cut F) (A.res R F a) :=
  ⟨h.gen,h.horiz.res h.gen.mds F,(h.gen.act_proj h.dp F).dr,(h.gen.act_proj h.dr F).dr,
    h.mob.apart_res h.dr h.da F⟩

lemma Act.duo_proj (h : A.Act Q P R a) (F) :
    A.Duo P R a Q (Q.cut F) (A.proj Q F) :=
  let d := h.dp.prod (h.dr.prod h.da)
  let e := ((Chart.cut_apart F).mpr d).symm
  ⟨h.gen,h.horiz,h.gen.mds.horizontal_proj ..,d.symm.prod (e.prod (h.mob.apart_obj e).identK)⟩

end

lemma Act.clip_left (h : A.Act Q P R a) (F) :
    A.deltaAct k P Q R a ≫ₖ A.clip k R Q F =
      A.clip k P Q F ≫ₖ A.deltaAct k (P.cut F) Q (R.cut F) (A.res R F a) := by
  rw [clip,clip,← h.seq_deltaAct k (h.gen.act_proj h.dr F),
    ← (h.gen.act_proj h.dp F).seq_deltaAct k (h.res F),
    h.horiz.proj_res h.gen.mds]

lemma Act.clip_right (h : A.Act Q P R a) (F) :
    A.deltaAct k P Q R a ≫ₖ A.clip k Q R F =
      A.clip k Q P F ≫ₖ A.deltaAct k P (Q.cut F) R a :=
  (h.duo_proj F).interchange _

namespace Generated

variable (h : A.Generated) (dp : Apart Q P)
include h dp

lemma epic_clip [Infinite ι] (F) :
    (A.clip k P Q F).Epic (A.delta k P Q) (A.delta k (P.cut F) Q) :=
  (h.act_proj dp F).epic k (h.mds.good_proj ..)

lemma ker_clip (F) : (A.clip k P Q F).ker = A.deltaSlot k P Q F := by
  rw [clip,(h.act_proj dp F).ker_deltaAct,ker_proj,deltaSlot_eq]

lemma preimage_clip (F X) :
    (A.clip k P Q F).rev.image (A.deltaSlot k (P.cut F) Q X) =
      A.deltaSlot k P Q (F + X) := by
  rw [deltaSlot_eq,deltaSlot_eq,clip,(h.act_proj dp F).preimage k (h.mds.has_slot ..)
    (h.mobile.apart_slot (h.act_proj dp F).dr _)]
  unfold proj
  rw [Ivl.rev_ident,(h.mds.has_slot ..).image_ident,A.slot_cut]

end Generated

namespace MDS

variable (h : A.MDS) (P Q)
include h

omit [ZoomGeometry] [T2Space G] [SecondCountableTopology G] in
lemma quot_tab (F) : (A.zTab k Q F).IsQuot (A.zObj k Q) :=
  ⟨h.lo_le_lo_zTab ..,A.hi_zTab ..⟩

lemma fwd_pitch (F) : (A.delta k P Q).Fwd ((A.obj P).amp (A.zTab k Q F)) :=
  (A.sub_delta ..).fwd.trans ((Ivl.Fwd.refl _).tensor (h.quot_tab ..).fwd)

lemma pitch_eq (F) :
    A.pitch k P Q F = (A.delta k P Q).step ((A.obj P).amp (A.zTab k Q F)) := by
  rw [pitch,(h.quot_tab ..).wk_proj (A.bare_zObj ..),Ivl.tensor_comm]; rfl

lemma hom_pitch (F) :
    (A.pitch k P Q F).Hom (A.delta k P Q) ((A.obj P).amp (A.zTab k Q F)) := by
  rw [h.pitch_eq]; exact (h.fwd_pitch ..).hom_step

lemma preimage_pitch {x} (F) (hx : ((A.obj P).amp (A.zTab k Q F)).Has x) :
    (A.pitch k P Q F).rev.image x = (A.delta k P Q).hi ⊓ x := by
  rw [h.pitch_eq,Ivl.rev_step,(h.fwd_pitch ..).image_step' hx,inf_comm]

variable {P Q}

lemma fold_pitch {F X : MP G ι} (hq : 0 < Q.width) (hf : F.mass = Q.width)
    (hx : X.mass < P.width) :
    A.Fold P Q (F + X) ((A.pitch 1 P Q F).rev.image
      ((A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X))) := by
  rw [add_comm,h.preimage_pitch _ _ _ _ ((h.has_slot ..).ampSub _)]
  exact h.fold_tab hq hf hx

lemma fold_ker_pitch {F : MP G ι} (hp : 0 < P.width) (hq : 0 < Q.width)
    (hf : F.mass = Q.width) : A.Fold P Q F (A.pitch 1 P Q F).ker := by
  have e := h.fold_pitch hq hf (P := P) (X := 0) (by simpa)
  simpa only [add_zero,A.slot_zero,Ivl.ampSub_lo,(h.hom_pitch ..).rel.rev.image_lo,
    Cut.mulVal_rev] using e

end MDS

lemma Act.pitch_left (h : A.Act Q P R a) (F) :
    A.deltaAct k P Q R a ≫ₖ A.pitch k R Q F =
    A.pitch k P Q F ≫ₖ (A.obj P).ampRel (A.obj R) (A.zTab k Q F) a := by
  rw [h.gen.mds.pitch_eq,h.gen.mds.pitch_eq]
  exact (h.subaction k).step (h.gen.mds.fwd_pitch ..) (h.gen.mds.fwd_pitch ..)
    ((h.mob.tab ..).hom h)
    ((Ivl.Fwd.refl _).wk (.refl _) (h.gen.mds.quot_tab ..).fwd le_rfl)

lemma Seams.epic_pitch (h : A.Seams) (d : P.wire ≠ Q.wire)
    (hp : 0 < P.width) (hq : 0 < Q.width) {F : MP G ι} (hf : F.mass = Q.width) :
    (A.pitch 1 P Q F).Epic (A.delta 1 P Q) ((A.obj P).amp (A.zTab 1 Q F)) := by
  have hh := h.mds.hom_pitch P Q 1 F
  refine ⟨hh,hh.rel.has_ran.size_eq_rk.mp ?_⟩
  have e := hh.rank_nullity
  rw [(h.mds.fold_ker_pitch hp hq hf).size h d hp hq,hf,h.rk_delta d hp hq] at e
  rw [((h.mobile.tab ..).ok h.mobile (Chart.apart_iff.mpr d.symm)).rk,h.mds.rk_obj,
    max_eq_left hp.le,h.mds.rk_zTab _ _ hq hf]
  simp [ZRank.lead_apply] at e
  rw [add_mul,add_comm] at e
  exact add_right_cancel e

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

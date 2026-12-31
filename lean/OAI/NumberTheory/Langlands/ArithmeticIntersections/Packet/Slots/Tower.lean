module

public import OAI.NumberTheory.Langlands.CutCylinderMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Roof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaAction

/-!
# Two-sided seam models the sum width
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
variable {F : MP G ι} {W : Chart G ι → Cut S} {x y : Cut S}

/-- Portion of seam over a given subobject. -/
abbrev shadow (A : Slots G ι S) (P Q : Chart G ι) (x : Cut S) :=
  (A.delta 1 P Q).hi ⊓ (A.obj P).ampSub (A.zObj 1 Q) x

lemma has_shadow (Q) (hx : (A.obj P).Has x) :
    (A.delta 1 P Q).Has (A.shadow P Q x) :=
  ⟨le_inf (Ivl.le _) ((A.lo_delta ..).trans_le (hx.ampSub _).1),inf_le_left⟩

namespace Act

variable (h : A.Act Q P R a)
include h

lemma ker_shadow :
    (A.deltaAct 1 P Q R a).ker = A.shadow P Q a.ker :=
  h.ker_deltaAct 1

lemma iso_shadow (g : A.HIso P R a) (hx : (A.obj P).Has x) (dx : Apart Q x) :
    (A.deltaAct 1 P Q R a).image (A.shadow P Q x) = A.shadow R Q (a.image x) := by
  have hy := g.iso.rel.has_image x
  have dy := h.da.imageK dx
  have e := h.preimage 1 hy dy
  rw [g.iso.rev_image_image hx] at e
  unfold shadow
  rw [← e, (h.iso 1 g).image_rev_image (has_shadow _ hy)]

lemma iso_shadow_right (g : A.HIso P R a) (hx : (A.obj Q).Has x)
    (dp : Apart x P) (dr : Apart x R) (da : Apart x a) :
    (A.deltaAct 1 P Q R a).image (A.shadow Q P x) = A.shadow Q R x := by
  have i := h.mob.apart_obj h.dp
  have j := h.mob.apart_obj h.dr
  have r := ((h.mob.apart_obj h.da.symm).prod da.symm).symm
  have e := congrArg (Cut.map (zStd 1)) (g.iso.rev.image_cyl_right hx (A.bare_obj _)
    ((h.mob.apart_obj j.symm).prod (h.mob.apart_obj dr).symm).symm
    ((h.mob.apart_obj i.symm).prod (h.mob.apart_obj dp).symm).symm r.revK)
  rw [Cut.map_image, Cut.map_cyl, Cut.map_cyl, Cut.map_wk,Cut.map_rev,
    Ivl.wk_rev (b := A.bare_zObj ..)] at e
  have iso := h.iso 1 g
  rw [A.delta_comm 1 P Q, A.delta_comm 1 R Q] at iso
  have s := (h.subaction' 1).preimage_inf (hx.ampSub _)
  rw [show ((A.obj P).ampRel (A.obj R) _ a).rev.image _ =
     (A.obj Q).ampSub (A.zObj 1 P) x from e] at s
  unfold shadow
  rw [← s, iso.image_rev_image (has_shadow _ hx)]

lemma bridge (g : A.HIso P R a) :
    (A.peak P Q).Bridge (A.peak R Q) (A.deltaAct 1 P Q R a) :=
  ⟨h.iso _ g, 1, zero_lt_one,fun X _ _ => h.iso_deltaSlot _ g X⟩

end Act

/-- Two positive widths in a scene, with stations. -/
structure Tower (A : Slots G ι S) (P Q : Chart G ι) : Prop extends A.Stations where
  p : 0 < P.width
  q : 0 < Q.width
  d : Apart P Q

omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry] in
lemma Tower.flip (t : A.Tower P Q) : A.Tower Q P :=
  ⟨t.toStations,t.q,t.p,t.d.symm⟩

omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry] in
lemma Berth.tower (p : A.Berth P Q F) : A.Tower (P.cut F) Q :=
  ⟨p.toStations,p.cut_pos,p.pos,Chart.apart_iff.mpr p.ne⟩

namespace Tower

open Langlands

variable (t : A.Tower P Q)
include t

omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry] in
lemma ne : P.wire ≠ Q.wire := Chart.apart_iff.mp t.d

omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry] in
lemma port (fm : F.mass = Q.width) : A.Port P Q F :=
  ⟨t.toStations,t.ne,t.q,fm⟩

lemma shadow_inf (hx : (A.obj P).Has x) (hy : (A.obj P).Has y)
    (dx : Apart Q x) (dy : Apart Q y) :
    A.shadow P Q (x ⊓ y) = A.shadow P Q x ⊓ A.shadow P Q y := by
  unfold shadow
  have c := t.mobile.coat 1 Q
  rw [(c.ok t.mobile t.d.symm).ampSub_inf hx hy (c.apart dx) (c.apart dy)]
  exact (inf_inf_inf_comm _ _ _ _ |>.trans (by rw [inf_idem])).symm

lemma swap [Infinite ι] :
    (A.peak P Q).Bridge (A.peak Q P) (A.delta 1 P Q).ident := by
  constructor
  · change Cut.Iso _ (A.delta 1 P Q) (A.delta 1 Q P)
    rw [A.delta_comm _ Q P]; exact Ivl.iso_ident _
  refine ⟨_,lt_min t.p t.q,fun X hx _ => ?_⟩
  exact (A.has_deltaSlot ..).image_ident.trans
    ((t.toSeams.deltaLaws' t.ne t.p t.q).slot_comm (lt_min_iff.mp hx).1 (lt_min_iff.mp hx).2)

variable [Infinite ι] [A.DetectionLaws]
omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry] in
lemma loft (fm : F.mass = Q.width) :
    ∃ L a, A.Berth L Q F ∧ (L.cut F).width = P.width ∧
      A.Act Q (L.cut F) P a ∧ A.HIso (L.cut F) P a := by
  obtain ⟨L,hw,dq⟩ := Q.supported.external G ι (P.width + Q.width)
  have p : A.Berth L Q F :=
    ⟨⟨t.toStations,Chart.apart_iff.mp dq,t.q,fm⟩,by rw [hw,fm]; exact lt_add_of_pos_left _ t.p⟩
  have e : (L.cut F).width = P.width := by rw [Chart.width_cut,hw,fm,add_sub_cancel_right]
  obtain ⟨a,ha,da⟩ := t.toScene.fresh_iso p.tower.d.symm t.d.symm e
  exact ⟨_,_,p,e,⟨t.toGenerated,ha.horizontal,p.tower.d.symm,t.d.symm,da⟩,ha⟩

lemma models : (A.peak P Q).Models (P.width + Q.width) := by
  obtain ⟨F,hf⟩ := MP.exists_mass G ι t.q.le
  obtain ⟨L,_,p,e,x,g⟩ := t.loft hf
  have h : L.width = P.width + Q.width := by rw [← e,Chart.width_cut,hf,sub_add_cancel]
  exact ⟨_,_,_,p.toPort,h,_,p.stitchBridge.seq (x.bridge g)⟩

lemma has (W) : (A.delta 1 P Q).Has (A.over W P Q) :=
  t.models.has _

variable [Replay S 1]

lemma comm (w : A.Invariant (P.width + Q.width) W) :
    A.over W P Q = A.over W Q P := by
  rw [over,over,add_comm Q.width]
  have m := t.flip.models
  rw [add_comm] at m
  exact (t.has W).image_ident.symm.trans
    (t.swap.image_ridge w Set.infinite_univ t.models m)

lemma transport (s : A.Tower R Q) (h : P.width = R.width)
    (w : A.Invariant (P.width + Q.width) W)
    (x : A.Act Q P R a) (g : A.HIso P R a) :
    (A.deltaAct 1 P Q R a).image (A.over W P Q) = A.over W R Q := by
  rw [over,over,← h]
  exact (x.bridge g).image_ridge w Set.infinite_univ t.models (by rw [h]; exact s.models)

end Tower

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

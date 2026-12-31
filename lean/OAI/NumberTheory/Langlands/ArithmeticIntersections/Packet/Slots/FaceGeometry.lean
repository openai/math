module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TowerCarrier
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Face

/-!
# Face tests rewritten using stitch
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
variable {z : Cut S}

lemma MDS.faceIn (m : A.MDS) (Q F) (hx : (A.obj P).Has x) :
    A.faceIn P Q F x =
      (A.pitch 1 P Q F).rev.image ((A.obj P).ampSub (A.zTab 1 Q F) x) := by
  rw [m.preimage_pitch _ _ _ _ (hx.ampSub _),Slots.faceIn,Ivl.ampSub,
    ← Ivl.corect_lo_right (hx.map _),Ivl.corect,Ivl.corect,A.hi_zTab]

namespace Port

variable (p : A.Port P Q F)
include p

lemma size_faceIn (hp : 0 < P.width) (hx : (A.obj P).Has x) (dx : Apart Q x) :
    (A.delta 1 P Q).size (A.faceIn P Q F x) =
      ZRank.lead 1 (Q.width + (A.obj P).size x) := by
  have e := p.toSeams.epic_pitch p.ne hp p.pos p.eqn
  have t := p.mobile.tab 1 Q F
  have h := t.ok p.mobile (Chart.apart_iff.mpr p.ne.symm)
  rw [p.mds.faceIn Q F hx,e.hom.size_rev_image (hx.ampSub _),
    (p.mds.fold_ker_pitch hp p.pos p.eqn).size p.toSeams p.ne hp p.pos,p.eqn,
    e.ran, inf_eq_left.mpr (hx.ampSub _).2,h.size hx (t.apart dx),p.mds.rk_zTab _ _ p.pos p.eqn]
  simp [ZRank.lead_apply,add_mul]

end Port

lemma Port.face_iff (p : A.Port P Q F)
    (hx : (A.obj P).Has x) (hy : (A.obj (P.cut F)).Has y) (hz : (A.obj Q).Has z) :
    A.Face P Q F x y z ↔
      (A.stitch P Q F).image ((A.obj P).ampSub (A.zTab 1 Q F) x) ≤
        ((A.obj (P.cut F)).corect (A.obj Q) y z).map (zStd 1) := by
  have a := p.toGenerated.act_proj (Chart.apart_iff.mpr p.ne.symm) F
  have w := (p.mds.hom_pitch P Q 1 F).rel.rev.has_image ((A.obj P).ampSub (A.zTab 1 Q F) x)
  have v := (A.sub_delta ..).within.has w
  have j : ((A.obj (P.cut F)).map (zStd 1)).IsQuot ((A.obj P).map (zStd 1)) :=
    ⟨Cut.map_mono _ (p.mds.isQuot P F).lo_le,rfl⟩
  have k := (hy.corect hz).map (zStd 1)
  rw [Ivl.map_tensor] at k
  rw [Face,p.mds.faceIn Q F hx, stitch,Cut.image_seq,clip,(a.subaction 1).image w,
    ((p.mobile.coat ..).hom a).image_le_iff v k,proj,Ivl.ampRel,Cut.map_ident,
    j.wk_proj (A.bare_zObj ..),Ivl.rev_ident,k.image_ident]
  rfl

lemma MDS.face_has (m : A.MDS) (Q F) (hx : (A.obj P).Has x) :
    (A.delta 1 P Q).Has (A.faceIn P Q F x) := by
  rw [m.faceIn Q F hx]
  exact (m.hom_pitch ..).rel.rev.has_image _

lemma Act.face_right (h : A.Act Q P R a)
    (hy : (A.obj Q).Has y) (dp : Apart y P) (dr : Apart y R) (da : Apart y a) (F) :
    (A.deltaAct 1 P Q R a).image (A.faceIn Q P F y) ≤ A.faceIn Q R F y := by
  have v := h.subaction' 1
  refine le_inf (v.hom.rel.has_image _).2 ?_
  rw [v.image (h.gen.mds.face_has P F hy),faceIn]
  apply le_trans (Cut.image_mono_right inf_le_right)
  have Z (T) := (A.zRep_zObj 1 Q).corect (A.zRep_zObj _ T)
    (Cut.ZRep.std _ y) (A.zRep_zTab _ T F).lo
  apply ((((A.zRep_zObj ..).ampRel _ _ _).image (Z P)).le (Z R))
  refine .of_forall fun i => ?_
  change ((A.obj P).wk (A.obj R) a (A.obj Q)).image
    ((A.obj Q).corect (A.obj P) y (A.slot P (trim F i))) ≤
    (A.obj Q).corect (A.obj R) y (A.slot R _)
  have P' := ((h.mob.apart_obj h.dp.symm).prod dp.symm).symm
  have R' := ((h.mob.apart_obj h.dr.symm).prod dr.symm).symm
  have a' := ((h.mob.apart_obj h.da.symm).prod da.symm).symm
  rw [Ivl.corect_comm,Ivl.corect_comm _ (A.obj R),
    h.horiz.hom.rel.image_corect' (h.gen.mds.has_slot ..) hy (A.bare_obj _)
      (h.mob.apart_obj P') (h.mob.apart_obj R') a' (h.mob.apart_slot P' _)]
  apply inf_le_right.trans
  exact Ivl.corect_mono _ _ (h.horiz.slot_le _) le_rfl

variable [Replay S 1]

omit [T2Space G] [SecondCountableTopology G] [ZoomGeometry] in
lemma Port.amp_le_iff (p : A.Port P Q F)
    (hx : (A.obj P).Has x) (hy : (A.obj P).Has y) (dx : Apart Q x) (dy : Apart Q y) :
    (A.obj P).ampSub (A.zTab 1 Q F) x ≤ (A.obj P).ampSub (A.zTab 1 Q F) y ↔ x ≤ y := by
  obtain ⟨_,x,y⟩ := ((p.ev_sub p.sat.play hx dx.symm).and (p.ev_sub _ hy dy.symm)).exists
  exact x.le_iff y

omit [Replay S 1] in
lemma Port.pitch_face (p : A.Port P Q F)
    (hp : 0 < P.width) (hx : (A.obj P).Has x) :
    (A.pitch 1 P Q F).image (A.faceIn P Q F x) = (A.obj P).ampSub (A.zTab 1 Q F) x := by
  rw [p.mds.faceIn Q F hx]
  exact (p.toSeams.epic_pitch p.ne hp p.pos p.eqn).image_rev_image (hx.ampSub _)

namespace FaceTests

variable {c d : ℝ} (f : A.FaceTests c W)
include f

omit [Replay S 1] in
lemma apart {α : Type*} [MulAction Sym α] {v : α}
    (hp : c < P.width) (dp : Apart v P) : Apart v (W P) :=
  dp.imp fun _ e => by rw [f.smul hp,e]

variable [Infinite ι] (h : A.Stations)
include h

lemma natural (x : A.Horizontal P R a) (hp : c < P.width) (hr : R.width = P.width) :
    a.image (W P) ≤ W R := by
  obtain ⟨Q,hq,d⟩ := (P.supported.prod (R.supported.prod (Cut.supported a))).external G ι P.width
  have q₁ := hp.trans_eq hq.symm
  have r₁ := hp.trans_eq hr.symm
  have q := f.nonneg.trans_lt q₁
  obtain ⟨F,hF⟩ := MP.exists_mass G ι q.le
  have k : A.Act Q P R a := ⟨h.toGenerated,x,d.fst,d.snd.fst,d.snd.snd⟩
  have p : A.Port P Q F := ⟨h,Chart.apart_iff.mp k.dp.symm,q,hF⟩
  have r : A.Port R Q F := ⟨h,Chart.apart_iff.mp k.dr.symm,q,hF⟩
  have dw := f.apart hp k.dp
  apply (r.amp_le_iff (x.hom.rel.has_image _) (f.has r₁) (k.da.imageK dw)
    (f.apart r₁ k.dr)).mp
  rw [← (h.mobile.tab ..).image k (f.has hp) dw,
    ← p.pitch_face (f.nonneg.trans_lt hp) (f.has hp), ← Cut.image_seq, ← k.pitch_left,
    Cut.image_seq,← r.pitch_face (f.nonneg.trans_lt r₁) (f.has r₁)]
  apply Cut.image_mono_right
  refine (Cut.image_mono_right (f.twin p.ne hp hq.symm hF)).trans ?_
  exact (k.face_right (f.has q₁) (f.apart q₁ k.dp.symm).symm (f.apart q₁ k.dr.symm).symm
    (f.apart q₁ k.da.symm).symm F).trans
    (f.twin r.ne.symm q₁ (hq.trans hr.symm) (by rw [hF,hq,hr]))

lemma invariant (hd : c < d) : A.Invariant d W where
  has hp := f.has (hd.trans_eq hp.symm)
  smul hp := f.smul (hd.trans_eq hp.symm)
  image {P Q a} hp hq g := by
    refine Ivl.eq_of_le_of_size_ge (I := A.obj Q)
      (f.natural h g.horizontal (hd.trans_eq hp.symm) (hq.trans hp.symm)) ?_
    rw [g.iso.size_image (f.has (hd.trans_eq hp.symm)),
      f.size (hd.trans_eq hp.symm),f.size (hd.trans_eq hq.symm)]

end FaceTests

omit [Replay S 1] in
lemma Berth.face_slot (p : A.Berth P Q F)
    (hx : (A.obj P).Has (W P)) (hy : (A.obj Q).Has y) :
    A.Face P Q F (W P) (A.slot P F) y ↔ A.Carried W P Q F y := by
  rw [slot,p.toPort.face_iff hx (Ivl.has_lo _) hy,
    Ivl.corect_lo_left _ hy]
  rfl

lemma Invariant.twin [Infinite ι] (p : A.Port P Q F)
    (e : P.width = Q.width) (w : A.Invariant P.width W) :
    A.Twin P Q F (W P) (W Q) := by
  have q : A.Port Q P F :=
    ⟨p.toStations,p.ne.symm,e.symm ▸ p.pos,p.eqn.trans e.symm⟩
  rw [Twin,q.mds.faceIn P F (w.has e.symm)]
  have hx := p.mds.face_has Q F (w.has rfl)
  rw [A.delta_comm] at hx
  have j := (p.thetaLaws q).junction
  rw [← (q.mds.hom_pitch ..).image_le_iff hx ((w.has e.symm).ampSub _),
    ← j.w,Cut.image_seq,p.pitch_face q.pos (w.has rfl)]
  exact (p.theta_ridge q w rfl).le

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

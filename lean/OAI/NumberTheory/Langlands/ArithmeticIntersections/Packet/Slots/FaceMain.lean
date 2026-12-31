module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.FaceGeometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FaceTheory

/-!
# Face test theorems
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
variable {F : MP G ι} {W : Chart G ι → Cut S} {x y : Cut S}
variable [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] [Replay S 1]

namespace FaceTests

variable {c e : ℝ} (f : A.FaceTests c W) (h : A.Stations)
include f h

omit [A.ArrowLaws] [Replay S 1] [A.DetectionLaws] [Uncountable ι] in
lemma carrier {V} (eq : ∀ P : Chart G ι, P.width = e → V P = W P)
    (hq : c < Q.width) (he : Q.width < e) :
    A.Carrier e V Q (W Q) where
  has := f.has hq
  carried {P F} n _ hp hf := by
    have ep := he.trans_eq hp.symm
    have p : A.Berth P Q F :=
      ⟨⟨h,n,f.nonneg.trans_lt hq,hf⟩,hf.trans_lt ep⟩
    rw [Carried, eq P hp]
    exact (p.face_slot (f.has (hq.trans ep)) (f.has hq)).mp (f.face n ep hq hf)

variable [A.SecantLaws]

/-- Recognize a divisor at an arbitrary width and propagate to any narrower
width still greater than c. -/
lemma recognize (he : c < e) :
    ∃ D : A.Divisor, D.deg = c ∧
      ∀ P : Chart G ι, c < P.width → P.width < e → W P = D P := by
  have hs (b) (hb : c < b) :
      ∃ t, c < t ∧ t < b ∧ t < e ∧ A.carryInf e W t < t := by
    obtain ⟨t,l,r⟩ := exists_between (lt_min hb he)
    obtain ⟨Q,rfl⟩ := Chart.exists_width G ι t
    obtain ⟨qb,qe⟩ := lt_min_iff.mp r
    have k := (f.carrier h (fun _ _ => rfl) l qe).bound
    exact ⟨_,l,qb,qe,(k.trans_eq (f.size l)).trans_lt l⟩
  obtain ⟨D,rfl,eq⟩ := h.toScene.support_criterion (f.invariant h he) f.nonneg he
    (fun _ hp => f.size (he.trans_eq hp.symm)) hs
  refine ⟨D,rfl,?_⟩
  intro P l pe
  obtain ⟨Q,hq,d⟩ := P.supported.external G ι (e-P.width)
  have u : A.Tower P Q :=
    ⟨h,D.nonneg.trans_lt l, (sub_pos.mpr pe).trans_eq hq.symm,d.symm⟩
  have x := f.has l
  have dx := f.apart l d
  have le := (u.carrier_iff (D.invariant e) (by rw [hq]; ring) x dx).mp
    (f.carrier h eq l pe)
  exact (Ivl.eq_of_le_of_size_ge ((u.over_le_shadow x dx l).mp le)
    ((f.size l).trans (D.size_eq_deg h.mds l.le).symm).le).symm

lemma recognize_all :
    ∃ D : A.Divisor, D.deg = c ∧ ∀ P : Chart G ι, c < P.width → W P = D P := by
  obtain ⟨R,r⟩ := Chart.exists_width G ι (c+1)
  obtain ⟨D,g,v⟩ := f.recognize h (show c < c+2 by linarith)
  refine ⟨D,g,?_⟩
  intro P hp
  obtain ⟨e,u⟩ := exists_gt (max R.width P.width)
  obtain ⟨re,pe⟩ := max_lt_iff.mp u
  obtain ⟨E,_,w⟩ := f.recognize h (hp.trans pe)
  have l : c < R.width := by linarith
  have dr : D.deg < R.width := by rwa [g]
  have eq : D = E :=
    Divisor.ext_val h.toScene dr ((v R l (by linarith)).symm.trans (w R l re))
  rw [eq]
  exact w P hp pe

end FaceTests

omit [A.ArrowLaws] in
lemma Divisor.faceTests (h : A.Stations) (D : A.Divisor)
    (w : ∀ P : Chart G ι, D.deg < P.width → W P = D P) :
    A.FaceTests D.deg W where
  nonneg := D.nonneg
  has hp := by rw [w _ hp]; exact D.has _
  smul {P} hp g := by rw [w P hp,w (g • P) hp,D.smul]
  size hp := by rw [w _ hp,D.size_eq_deg h.mds hp.le]
  twin n hp e hf := by
    rw [w _ hp,w _ (hp.trans_eq e)]
    exact (D.invariant _).twin ⟨h,n,D.nonneg.trans_lt (hp.trans_eq e),hf⟩ e
  face {P Q F} n hp hq hf := by
    have p : A.Berth P Q F :=
      ⟨⟨h,n,D.nonneg.trans_lt hq,hf⟩,hf.trans_lt hp⟩
    rw [w _ hq, w _ (hq.trans hp), p.face_slot (W := D.val) (D.has _) (D.has _),
      p.carried_iff (D.invariant _), p.tower.comm (D.invariant _),p.tower.flip.over_divisor hq]

variable {D E : A.Divisor}

section
omit [A.ArrowLaws]

omit [A.DetectionLaws] [Replay S 1] [Uncountable ι] in
lemma Act.preimage_shadow (k : A.Act Q P R a) (E : A.Divisor) :
    (A.deltaAct 1 P Q R a).rev.image (A.shadow Q R (E Q)) =
    (A.delta 1 P Q).hi ⊓ ((A.obj P).corect (A.obj Q) a.ker (E Q)).map (zStd 1) := by
  have h := E.has Q
  have dp := k.mob.apart_obj ((k.mob.apart_obj k.dp.symm).prod (E.apart k.dp.symm)).symm
  have dr := k.mob.apart_obj ((k.mob.apart_obj k.dr.symm).prod (E.apart k.dr.symm)).symm
  have da := ((k.mob.apart_obj k.da.symm).prod (E.apart k.da.symm)).symm
  have e := k.horiz.hom.rev_image_corect (Ivl.has_lo _) h (A.bare_obj _) dp dr da dr.loK
  rw [Ivl.corect_lo_left _ h,k.horiz.hom.rel.rev.image_lo,Cut.mulVal_rev] at e
  have l := congrArg (Cut.map (zStd 1)) e
  rw [Cut.map_image,Cut.map_rev,Cut.map_wk,Cut.map_cyl] at l
  rw [shadow,(k.subaction' 1).preimage_inf (h.ampSub _),A.delta_comm 1 Q P]
  exact congrArg _ l

variable [A.DivisorAlgebra]

lemma Berth.le_sum (p : A.Berth P Q F)
    (hd : D.deg < (P.cut F).width) (he : E.deg < Q.width)
    (hx : (A.obj P).Has x) (dx : Apart Q x) :
    x ≤ (D + E : A.Divisor) P ↔ A.Face P Q F x (D (P.cut F)) (E Q) := by
  -- Choose first step and transport E to a kernel on residual seam.
  have dp := Chart.apart_iff.mpr p.ne.symm
  obtain ⟨R,r,dr⟩ := Q.supported.external G ι (P.width-D.deg)
  have hr : F.mass < R.width := by rw [Chart.width_cut] at hd; linarith
  obtain ⟨a,da,d⟩ := D.fresh_rep_to p.toScene dp dr.symm r (F.mass_nonneg.trans_lt hr)
  have q : A.Berth R Q F := ⟨⟨p.toStations,Chart.apart_iff.mp dr,p.pos,p.eqn⟩,hr⟩
  have k : A.Act Q P R a := ⟨p.toGenerated,da.good.horizontal,dp,dr.symm,d⟩
  have c := p.mobile.tab 1 Q F
  rw [da.add_apply, ← k.horiz.hom.image_le_iff hx (E.has _),
    ← q.toPort.amp_le_iff (k.horiz.hom.rel.has_image _) (E.has _) (d.imageK dx) (E.apart k.dr),
    ← c.image k hx dx]
  have ix := (c.hom k).rel.has_image ((A.obj P).ampSub (A.zTab 1 Q F) x)
  have eq : (A.stitch R Q F).rev.image (A.over E (R.cut F) Q) =
      (A.obj R).ampSub (A.zTab 1 Q F) (E R) := by
    rw [q.over (E.invariant _),
      q.stitchLaws.iso.rev_image_image ((E.has _).ampSub _)]
  have z := p.stitchLaws.iso.rel.has_image ((A.obj P).ampSub (A.zTab 1 Q F) x)
  rw [← eq, ← q.stitchLaws.iso.hom.image_le_iff ix (q.tower.has E),
    ← Cut.image_seq, k.stitch_left p.stitchLaws q.stitchLaws, Cut.image_seq,
    ((k.res F).subaction 1).hom.image_le_iff z (q.tower.has E),
    q.tower.comm (E.invariant _), q.tower.flip.over_divisor he, (k.res F).preimage_shadow,
    da.ker_res p.mds, le_inf_iff, and_iff_right z.2,p.toPort.face_iff hx (D.has _) (E.has _)]

end

variable [A.SecantLaws] [A.DivisorLaws]

lemma mkFaceLaws (u : A.Scene → A.Stations) : A.FaceLaws where
  size_faceIn h _ _ _ n hf hp hq _ hx dx :=
    Port.size_faceIn ⟨u h,n,hq,hf⟩ hp hx dx.symm
  faceTests_iff h {_ _} := by
    constructor
    · exact fun f => f.recognize_all (u h)
    · rintro ⟨D,rfl,w⟩
      exact D.faceTests (u h) w
  le_sum_iff_face h D E {P Q F} n hf hp hq _ hx dx := by
    let := h.divisorAlgebra
    have hd := D.nonneg
    have he := E.nonneg
    have p : A.Berth P Q F :=
      ⟨⟨u h,n,by linarith,hf⟩,by rw [Chart.width_cut] at hp; linarith⟩
    exact p.le_sum (by linarith) (by linarith) hx dx.symm

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

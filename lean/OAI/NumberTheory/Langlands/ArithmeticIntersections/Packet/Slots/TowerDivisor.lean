module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Tower

/-!
# Seam divisor formulas

Over a divisor at sum width, stitch/replication identify the invariant in the
seam. When the degree is below the first width, it is exactly the part over
that divisor's subspace on that axis, since kernels induce one another.
Furthermore pitch with a clean gauge maps it onto the amplified subspace.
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
variable {D : A.Divisor}

namespace Berth

variable (p : A.Berth P Q F)
include p

variable [Infinite ι]

lemma ker_eq_shadow (x : A.Act Q P R a) (hr : F.mass < R.width) :
    (A.stitch P Q F).image ((A.obj P).ampSub (A.zTab 1 Q F) a.ker) =
    A.shadow (P.cut F) Q (A.res R F a).ker := by
  have r : A.Berth R Q F :=
    ⟨⟨p.toStations,Chart.apart_iff.mp x.dr.symm,p.pos,p.eqn⟩,hr⟩
  rw [← (x.res F).ker_shadow,← (x.mob.tab ..).ker x]
  exact Cut.Sq.image_ker (x.stitch_left p.stitchLaws r.stitchLaws) ((x.mob.tab ..).hom x).rel
    p.stitchLaws.iso r.stitchLaws.iso ((x.res F).subaction _).hom.rel

variable [Replay S 1] [A.DetectionLaws]

lemma over_divisor (hd : D.deg < (P.cut F).width) :
    A.over D (P.cut F) Q = A.shadow (P.cut F) Q (D (P.cut F)) := by
  obtain ⟨R,wr,dr⟩ := Q.supported.external G ι (P.width - D.deg)
  have hr : F.mass < R.width := by rw [Chart.width_cut] at hd; linarith
  have dp : Apart Q P := Chart.apart_iff.mpr p.ne.symm
  obtain ⟨a,ha,da⟩ := D.fresh_rep_to p.toScene dp dr.symm wr (F.mass_nonneg.trans_lt hr)
  have x : A.Act Q P R a := ⟨p.toGenerated, ha.good.horizontal,dp,dr.symm,da⟩
  rw [p.over (D.invariant _),← ha.ker, p.ker_eq_shadow x hr,ha.ker_res p.mds]

omit [A.DetectionLaws] in
lemma pitch_divisor (c : D.Clean F) :
    (A.pitch 1 (P.cut F) Q F).image (A.over D (P.cut F) Q) =
      (A.obj (P.cut F)).ampSub (A.zTab 1 Q F) (D (P.cut F)) := by
  have d := Chart.apart_iff.mpr p.ne.symm
  rw [p.over (D.invariant _), ← Cut.image_seq, p.toGenerated.stitch_pitch d p.stitchLaws,
    (p.mobile.tab ..).image (p.toGenerated.act_proj d F) (D.has P) (D.apart d), c.image p.mds]

end Berth

namespace Tower

variable [Infinite ι] [A.DetectionLaws] [Replay S 1] (t : A.Tower P Q)
include t

lemma over_divisor (hd : D.deg < P.width) :
    A.over D P Q = A.shadow P Q (D P) := by
  obtain ⟨F,hf⟩ := MP.exists_mass G ι t.q.le
  obtain ⟨_,_,p,e,x,g⟩ := t.loft hf
  rw [← p.tower.transport t e (D.invariant _) x g,
    p.over_divisor (by rw [e]; exact hd),x.iso_shadow g (D.has _) (D.apart x.dp),D.image t.mds g]

lemma pitch_divisor (c : D.Clean F) (fm : F.mass = Q.width) :
    (A.pitch 1 P Q F).image (A.over D P Q) =
      (A.obj P).ampSub (A.zTab 1 Q F) (D P) := by
  obtain ⟨_,_,p,e,x,g⟩ := t.loft fm
  rw [← p.tower.transport t e (D.invariant _) x g, ← Cut.image_seq, x.pitch_left, Cut.image_seq,
    p.pitch_divisor c, (t.mobile.tab ..).image x (D.has _) (D.apart x.dp),D.image t.mds g]

end Tower

-- Testing containment by pitch
lemma MDS.pitch_shadow (m : A.MDS) (Q F) (hx : (A.obj P).Has x) :
    (A.pitch 1 P Q F).image (A.shadow P Q x) ≤ (A.obj P).ampSub (A.zTab 1 Q F) x := by
  rw [(m.hom_pitch ..).image_le_iff (has_shadow Q hx) (hx.ampSub _),
    m.preimage_pitch _ _ _ _ (hx.ampSub _)]
  have j := m.quot_tab Q 1 F
  refine inf_le_inf_left _ ?_
  exact sup_le_sup (Cut.tensor_mono le_rfl j.hi_eq.ge)
    ((Ivl.IsQuot.refl _).tensor j).lo_le

namespace Tower

variable [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] [Replay S 1]
variable (t : A.Tower P Q)
include t

lemma over_le_shadow (hx : (A.obj P).Has x) (dx : Apart Q x)
    (hd : D.deg < P.width) :
    A.over D P Q ≤ A.shadow P Q x ↔ D P ≤ x := by
  refine ⟨fun h => ?_,fun h => (t.over_divisor hd).trans_le
    (inf_le_inf_left _ (Ivl.ampSub_mono _ _ h))⟩
  obtain ⟨F,fm,c⟩ := D.exists_cut t.toScene t.q.le
  have p := t.port fm
  obtain ⟨_,xd,xx⟩ :=
    ((p.ev_sub t.sat.play (D.has P) (D.apart t.d.symm).symm).and (p.ev_sub _ hx dx.symm)).exists
  apply (xd.le_iff xx).mp
  rw [← t.pitch_divisor c fm]
  exact (Cut.image_mono_right h).trans (t.mds.pitch_shadow _ _ hx)

lemma kill_iff (x : A.Act Q P R a) (hd : D.deg < P.width) :
    A.over D P Q ≤ (A.deltaAct 1 P Q R a).ker ↔ D P ≤ a.ker := by
  rw [x.ker_shadow]
  exact t.over_le_shadow x.horiz.hom.rel.has_ker x.da.kerK hd

lemma test_iff (x : A.Act Q P R a) (hy : (A.obj R).Has y) (dy : Apart Q y)
    (hd : D.deg < P.width) :
    (A.deltaAct 1 P Q R a).image (A.over D P Q) ≤ A.shadow R Q y ↔
    a.image (D P) ≤ y := by
  rw [(x.subaction _).hom.image_le_iff (t.has _) (has_shadow Q hy),
    x.preimage 1 hy dy, x.horiz.hom.image_le_iff (D.has P) hy]
  exact t.over_le_shadow (x.horiz.hom.rel.rev.has_image _) (x.da.revK.imageK dy) hd

omit [A.ArrowLaws] in
lemma over_eq_ker (x : A.Act Q P R a) (d : D.Rep P R a) :
    A.over D P Q = (A.deltaAct 1 P Q R a).ker := by
  rw [x.ker_shadow,d.ker,t.over_divisor d.lt]

end Tower

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

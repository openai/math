module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TowerDivisor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CarrierLayer

/-!
# Seam occupancy criterion for carriers

A carrier can be tested at *any* stitch, even at any seam with
one axis external to the carrier: transport along an isomorphism
on that axis.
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
variable [Infinite ι] [A.DetectionLaws] [Replay S 1]
variable {e t : ℝ}

omit [A.DetectionLaws] in
lemma Berth.carried_iff (p : A.Berth P Q F) (w : A.Invariant P.width W) :
    A.Carried W P Q F y ↔ A.over W (P.cut F) Q ≤ A.shadow Q (P.cut F) y := by
  have hh : (A.delta 1 Q (P.cut F)).Has (A.over W (P.cut F) Q) := by
    rw [p.over w,A.delta_comm]
    exact p.stitchLaws.iso.rel.has_image _
  rw [shadow,le_inf_iff,and_iff_right hh.2, Carried,← p.over w,Cut.map_cyl]

namespace Tower

variable (u : A.Tower P Q)
include u

lemma move_carrier (v : A.Tower R Q) (e : P.width = R.width)
    (w : A.Invariant (P.width + Q.width) W)
    (hy : (A.obj Q).Has y) (dp : Apart P y) (dr : Apart R y)
    (le : A.over W P Q ≤ A.shadow Q P y) :
    A.over W R Q ≤ A.shadow Q R y := by
  obtain ⟨a,g,d⟩ := u.toScene.fresh_iso (u.d.prod dp).symm (v.d.prod dr).symm e
  have x : A.Act Q P R a := ⟨u.toGenerated,g.horizontal,u.d.symm,v.d.symm,d.symm.fst.symm⟩
  rw [← u.transport v e w x g, ← x.iso_shadow_right g hy dp.symm dr.symm d.symm.snd.symm]
  exact Cut.image_mono_right le

lemma carrier_iff' (w : A.Invariant e W) (he : P.width + Q.width = e)
    (hy : (A.obj Q).Has y) (dp : Apart P y) :
    A.Carrier e W Q y ↔ A.over W P Q ≤ A.shadow Q P y := by
  subst e
  constructor
  · intro c
    obtain ⟨F,hf⟩ := MP.exists_mass G ι u.q.le
    obtain ⟨R,hr,d⟩ := (Q.supported.prod (Cut.supported y)).external G ι (P.width+Q.width)
    have p : A.Berth R Q F :=
      ⟨⟨u.toStations,Chart.apart_iff.mp d.fst,u.q,hf⟩,by linarith [u.p]⟩
    have e : (R.cut F).width = P.width := by rw [Chart.width_cut,hr,hf,add_sub_cancel_right]
    apply p.tower.move_carrier u e (by rw [e]; exact w) hy ((Chart.cut_apart _).mpr d.snd) dp
    exact (p.carried_iff (by rw [hr]; exact w)).mp (c.carried p.ne d.snd hr hf)
  · intro le
    refine ⟨hy,?_⟩
    intro R F n dy hr hf
    have p : A.Berth R Q F := ⟨⟨u.toStations,n,u.q,hf⟩,by linarith [u.p]⟩
    apply (p.carried_iff (by rw [hr]; exact w)).mpr
    exact u.move_carrier p.tower (by rw [Chart.width_cut,hr,hf,add_sub_cancel_right]) w hy
      dp ((Chart.cut_apart _).mpr dy) le

lemma carrier_iff (w : A.Invariant e W) (he : P.width + Q.width = e)
    (hx : (A.obj P).Has x) (dx : Apart Q x) :
    A.Carrier e W P x ↔ A.over W P Q ≤ A.shadow P Q x := by
  subst e
  rw [u.flip.carrier_iff' w (add_comm ..) hx dx,u.comm w]

end Tower

namespace Stations

open Langlands

variable (h : A.Stations)
include h

omit [Infinite ι] [A.DetectionLaws] [Replay S 1] in
lemma carrier_smul (w : A.Invariant e W) (hx : A.Carrier e W P x) (g : Sym) :
    A.Carrier e W (g • P) (g • x) := by
  constructor
  · rw [← h.mobile.smul_obj]
    exact hx.has.smul g
  intro R F ne dx hr hf
  obtain ⟨Q,rfl⟩ : ∃ Q, g • Q = R := ⟨_,smul_inv_smul g R⟩
  have n := Chart.apart_iff.mp ((apart_smul g).mp (Chart.apart_iff.mpr ne))
  have c := hx.carried n ((apart_smul g).mp dx) (show Q.width = e from hr) (show F.mass = P.width from hf)
  unfold Carried Ivl.ampSub at c
  have le := Cut.smul_mono g c
  dsimp only at le
  rw [Cut.smul_image,h.mobile.smul_stitch,Cut.smul_cyl,Ivl.smul_zStd,h.mobile.smul_obj,
    h.mobile.smul_zTab,Cut.smul_zStd,w.smul (P := Q) hr,Cut.smul_zStd,Cut.smul_cyl,
    h.mobile.smul_obj,h.mobile.smul_obj] at le
  exact le

lemma carrier_res (w : A.Invariant P.width W)
    (ha : A.Horizontal P R a) (hk : W P ≤ a.ker)
    (hm : 0 < F.mass) (hp : F.mass < P.width) (hr : F.mass < R.width) :
    A.Carrier P.width W (P.cut F) (A.res R F a).ker := by
  obtain ⟨Q,hq,d⟩ := (P.supported.prod (R.supported.prod (Cut.supported a))).external G ι F.mass
  have p : A.Berth P Q F :=
    ⟨⟨h,Chart.apart_iff.mp d.fst.symm,by rw [hq]; exact hm,hq.symm⟩,hp⟩
  have x : A.Act Q P R a := ⟨h.toGenerated,ha,d.fst,d.snd.fst,d.snd.snd⟩
  rw [p.tower.carrier_iff w (by rw [Chart.width_cut,hq,sub_add_cancel])
    (x.res F).horiz.hom.rel.has_ker (x.res F).da.kerK,
    ← p.ker_eq_shadow x hr,p.over w]
  exact Cut.image_mono_right (Ivl.ampSub_mono _ _ hk)

lemma layer : A.CLayer where
  divisor {e W D} le {Q} hq he := by
    refine ⟨D.has Q, ?_⟩
    intro P F n dp hp hf
    have p : A.Berth P Q F :=
      ⟨⟨h,n,D.nonneg.trans_lt hq,hf⟩,by rw [hf,hp]; exact he⟩
    have c : A.Carried D P Q F (D Q) := by
      rw [p.carried_iff (D.invariant _), p.tower.comm (D.invariant _),p.tower.flip.over_divisor hq]
    exact le_trans (Cut.image_mono_right (Ivl.ampSub_mono _ _ (le _ hp))) c
  grid {e W} w {t} ht he :=
    have tower {P Q} (hp : P.width = t) (hq : Q.width = e-t) (d : Apart Q P) :
        A.Tower P Q := ⟨h,hp.symm ▸ ht,hq.symm ▸ sub_pos.mpr he,d.symm⟩
    { hi := by
        intro P hp
        obtain ⟨Q,hq,d⟩ := P.supported.external G ι (e-t)
        have u := tower hp hq d
        rw [u.carrier_iff w (by rw [hp,hq]; ring) (Ivl.has_hi _)
          (h.mobile.apart_obj d).hiK,shadow,Ivl.ampSub_hi]
        exact le_inf (u.has W).2 ((u.has W).2.trans (A.has_delta ..).2)
      from_test := by
        intro P Q F y hy hq n dp hp hf c
        subst e t
        have p : A.Berth P Q F := ⟨⟨h,n,ht,hf⟩,by rw [hf]; exact he⟩
        exact (p.tower.carrier_iff' w (by rw [Chart.width_cut,hf,sub_add_cancel]) hy
          ((Chart.cut_apart _).mpr dp)).mpr ((p.carried_iff w).mp c)
      inf := by
        intro P x y hp hx hy
        obtain ⟨Q,hq,d⟩ :=
          (P.supported.prod ((Cut.supported x).prod (Cut.supported y))).external G ι (e-t)
        have u := tower hp hq d.fst
        have e' : P.width + Q.width = e := by rw [hp,hq]; ring
        rw [u.carrier_iff w e' (hx.has.inf hy.has) (d.snd.fst.infK d.snd.snd),
          u.shadow_inf hx.has hy.has d.snd.fst d.snd.snd]
        exact le_inf ((u.carrier_iff w e' hx.has d.snd.fst).mp hx)
          ((u.carrier_iff w e' hy.has d.snd.snd).mp hy)
      smul := fun _ _ hx => h.carrier_smul w hx _
      image := by
        intro P R x a hp hr g hx
        obtain ⟨Q,hq,d⟩ :=
          ((P.supported.prod R.supported).prod
            ((Cut.supported a).prod (Cut.supported x))).external G ι (e-t)
        have u := tower hp hq d.fst.fst
        have v := tower hr hq d.fst.snd
        have e' : P.width + Q.width = e := by rw [hp,hq]; ring
        have act : A.Act Q P R a :=
          ⟨h.toGenerated,g.horizontal,d.fst.fst,d.fst.snd,d.snd.fst⟩
        rw [v.carrier_iff w (by rw [hr,hq]; ring) (g.iso.rel.has_image _) (d.snd.fst.imageK d.snd.snd),
          ← u.transport v (hp.trans hr.symm) (e'.symm ▸ w) act g, ← act.iso_shadow g hx.has d.snd.snd]
        exact Cut.image_mono_right ((u.carrier_iff w e' hx.has d.snd.snd).mp hx)
      res_ker := by
        intro P R a g hp hk F hf hr
        subst e
        rw [Chart.width_cut] at hf
        exact h.carrier_res w g.horizontal hk (by linarith) (by linarith) hr
    }

end Stations
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

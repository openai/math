module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Flag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge

/-!
# Archimedean test form

For both uses (curve itself for critical; family power for high)
the pose's pullback of the flag differential is compactly supported
and matches the holomorphic primitives in the swan. This connects
the radial input (formulated in terms of chart primitives)
to period computations with actual geometry.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Plate Esis Esis.Garden Esis.Polar
open CategoryTheory Filter _root_.Topology Topology
open scoped Common.Analytic
open Nat (Primes)

variable {p : Primes} {s : Stair p} {E : EC ℚ}

namespace SwanD

variable {D : ℕ} [Tall D] (a : SwanD D E) (y : E.cofShape → ℤ)

private lemma rising (x : ℝ) : IsPreconnected {z : ℂ | x < z.im} :=
  (convex_halfSpace_gt Complex.imCLM.isLinear x).isPreconnected

private lemma constant {S : Set ℂ} (hs : IsPreconnected S) (hne : S.Nonempty)
    (v : ℂ → E.LieOver ℂ) (hv : ContinuousOn v S) (e : ∀ z ∈ S, E.expB here (v z) = 0) :
    ∃ x, ∀ z ∈ S, v z = E.perZ x := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨x,hx⟩ := E.exists_perZ here (e z hz)
  have h := (E.expB_isCoveringMap here).eqOn_of_comp_eqOn hs hv continuousOn_const
    (fun w hw => (e w hw).trans (E.expB_perZ here x).symm) hz hx.symm
  exact ⟨x,fun _ hw => h hw⟩

lemma run_top (M) : ∃ x, Tendsto (a.run M) (comap Complex.im atTop) (𝓝 (E.perZ x)) := by
  obtain ⟨g,hg⟩ := E.localIso_expB here 0
  let f (z) := E.expB here (a.run M z)
  have t : Tendsto f (comap Complex.im atTop) (𝓝 (E.expB here 0)) := by
    rw [map_zero]
    exact a.cusp M
  have u := t.eventually (hg.right.and hg.smooth_inv.eventually)
  obtain ⟨L,k⟩ := eventually_atTop.mp
    (eventually_comap.mp ((tendsto_comap.eventually (eventually_gt_atTop 0)).and u))
  obtain ⟨x,hx⟩ := constant (rising L) ⟨⟨0,L+1⟩,lt_add_one L⟩
    (fun z => a.run M z - g (f z))
    (by
      intro z hz
      obtain ⟨hz,-,d⟩ := k z.im (le_of_lt hz) z rfl
      exact ((a.smooth M z hz).continuousAt.sub
        (d.continuousAt.comp (a.cov.cont _ hz))).continuousWithinAt)
    (fun z hz => by rw [map_sub,sub_eq_zero]; exact (k z.im (le_of_lt hz) z rfl).2.1.symm)
  have h := (hg.smooth_inv.continuousAt.tendsto.comp t).const_add (E.perZ x)
  rw [hg.eq, add_zero] at h
  exact ⟨x, h.congr' ((tendsto_comap.eventually (eventually_gt_atTop L)).mono
    (fun z hz => (sub_eq_iff_eq_add.mp (hx z hz)).symm))⟩

private lemma matchesPull {L : ℕ} [Tall L] (r : Label L → Label D)
    (t : ℕ) {f : vine L t ⟶ E.qp}
    (ht : Tendsto (f.pt here) (cocompact _) (𝓝 (0 : E.pt here)))
    (hc : ∀ M (q : Plane t), 0 < q.1.im →
      f.pt here ((book L t here).ch M q) =
        E.expB here (a.run (r M) q.1)) :
    Matches (book L t here) (fun M => a.K0 y (r M))
      (((vine L t).scene here).pull (E.qp.scene here).toStage
        (f.pt here) (E.flageta here y)) := by
  have hs := (f.hol_pt here).smooth
  let b := book L t here
  let v := Module.Dual.extendRCLike (𝕜 := ℂ) (E.sheer y)
  have re (z) : (v z).re = E.sheer y z :=
    Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) _ _
  have vz (x) : ∃ n : ℤ, (v (E.perZ x)).re = n := by
    rw [re,E.sheer_perZ]
    exact ⟨_,rfl⟩
  have sm (M) (z : ℂ) (hz : 0 < z.im) : ContinuousAt (a.run (r M)) z :=
    (a.smooth _ _ hz).continuousAt
  constructor
  · constructor
    · intro M z hz
      refine (v.toContinuousLinearMap.analyticAt _).comp ?_
      obtain ⟨g,hg⟩ := E.localIso_expB here (a.run (r M) z)
      refine Scene.holAt_salon_iff.mp ((hg.holAt_iff_post (sm M z hz)).mpr ?_)
      let i (z : ℂ) : HolPlane t := (z,0)
      obtain ⟨j,hj⟩ := b.iso M (i z) hz
      exact (((Scene.holAt_salon_iff.mpr (analyticAt_id.prod analyticAt_const)).trans
        hj.hol).trans (f.hol_pt here _)).congr
        ((Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono
          fun w hw => hc M (ofHol (i w)) hw)
    · intro γ M
      obtain ⟨x,hx⟩ := constant (rising 0) ⟨⟨0,1⟩,by simp⟩
        (fun z => a.run (r (tag γ M)) (mz γ z) - a.run (r M) z)
        (fun z hz =>
          (((sm _ _ (mz_pos (det_pos γ) hz)).comp (mz_analytic (det_pos γ) hz).continuousAt).sub
            (sm M _ hz)).continuousWithinAt)
        (by
          intro z hz
          rw [map_sub,sub_eq_zero]
          exact (hc _ (move γ (z,0)) (move_pos γ hz)).symm.trans
            ((congrArg _ (b.switch γ M (z,0) hz)).trans (hc _ _ hz)))
      exact ⟨_,vz x,fun z hz => by
        change v _ = v _ + _
        rw [← map_add]
        exact congrArg v (eq_add_of_sub_eq' (hx z hz))⟩
    · intro M
      obtain ⟨x,hx⟩ := a.run_top (r M)
      exact ⟨_,vz x,v.continuous_of_finiteDimensional.continuousAt.tendsto.comp hx⟩
  · exact fun x => (E.good_flageta here y _).pull (hs x)
  · obtain ⟨V,hV,h⟩ := mem_cocompact.mp (ht.eventually (E.van_flageta here y))
    refine ⟨V,hV,fun x hx => ?_⟩
    rw [Stage.pull_apply, show E.flageta _ _ _ = 0 from @h x hx, map_zero]
  · refine ⟨EC.bend, ⟨EC.bend_contDiff, fun n x => EC.bend_add_int x n, EC.bend_loc_zero⟩,
      fun M q hq => ?_⟩
    change _ = (flat t).df (fun z => EC.bend (v (a.run (r M) z.1)).re) q
    simp only [re]
    refine (((book _ _ here).smoothAt M hq).pull_pull (hs _) _).trans ?_
    refine E.pull_flageta_chart here y (u := fun w => a.run (r M) w.1) ?_
      ((near_high hq).mono fun _ h => hc M _ h)
    exact Stage.smoothAt_room_iff.mpr ((near_high hq).mono fun w hw =>
      (a.smooth _ _ hw).comp w contDiffAt_fst)

theorem matchesHigh (t : ℕ) :
    Matches (book D t here) (a.K0 y)
      (((vine D t).scene here).pull (E.qp.scene here).toStage
        ((a.pose.high t).pt here) (E.flageta here y)) :=
  a.matchesPull y id t (a.pose.feedsHigh t here).tends
    (fun M _ h => a.pose_high_ch t M h)

end SwanD

namespace Swan

variable (a : Swan s E) (y : E.cofShape → ℤ)

theorem matchesLow (j : ℕ) :
    Matches (book (s.D j) 0 here) (a.K y j)
      (((vine (s.D j) 0).scene here).pull (E.qp.scene here).toStage
        ((a.pose.low j).pt here) (E.flageta here y)) :=
  a.toSwanD.matchesPull y (redLabel (s.base j)) 0 (a.pose.feedsLow j here).tends
    (fun M _ h => a.pose_low_ch j M h)

end Swan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

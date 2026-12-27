module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.TapeApprox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

open Film MeasureTheory

variable {F : Level}

private lemma opens {m : Mesh} (s : Step F m) :
    ∃ q : Profile, q.Lsc ∧ q ≤ s.prof ∧ q.mu = s.prof.mu := by
  let C i := (m.stripe (F := F) i).cell
  have l i : (C i).openProfile.Lsc :=
    ⟨⟨(C i).openProfile_nonneg, (C i).compact_openProfile⟩,
      (C i).lowerSemicontinuous_openProfile⟩
  refine ⟨∑ i ∈ s.supp, s.h i • (C i).openProfile,
    Profile.Lsc.sum (fun i _ => (l i).smul (s.nn _)),
    Finset.sum_le_sum (fun i _ =>
      smul_le_smul_of_nonneg_left ((C i).openProfile_le .left) (s.nn i)), ?_⟩
  simp_rw [Step.prof, Stripe.packet, Profile.mu_sum, Profile.mu_smul,
    TimeCell.mu_openProfile, TimeCell.mu_profile]
  rfl

open scoped Profile.MassTopology

private lemma step {p : Profile} (hp : 0 ≤ p) (hF : p.AtLevel F)
    {ε C : ℝ} (he : 0 < ε) (hc : 1 < C) :
    ∃ (m : Mesh) (s : Step F m), s.prof.mu = p.mu ∧ dist p s.prof ≤ ε ∧ m.d ≤ ε ∧
      ∀ i, ∃ z ∈ closure (m.stripe i).set, s.h i ≤ C * p z := by
  obtain ⟨u,hu,cov⟩ := Profile.exists_steps hp hF Mesh.tendsto_test
  have mesh := Mesh.tendsto_test.eventually_le_const he
  rcases (Profile.mu_nonneg hp).eq_or_lt with hz|pos
  · obtain ⟨n,hn⟩ := mesh.exists
    refine ⟨_,(u n).scale (a := 0) le_rfl, ?_, ?_, hn, fun i => ?_⟩
    · rw [Step.scale_prof, zero_smul, Profile.mu_zero, hz]
    · rw [Step.scale_prof, zero_smul, Profile.dist_mass, sub_zero, abs_of_nonneg hp, ← hz]; exact he.le
    · obtain ⟨z,hz,_⟩ := cov n i
      exact ⟨z,hz,by rw [Step.scale_h, zero_mul]
                     exact mul_nonneg (zero_lt_one.trans hc).le (hp z)⟩
  have mu := (Profile.continuous_mu.tendsto p).comp hu
  have a := (tendsto_const_nhds (x := p.mu)).div mu pos.ne'
  rw [div_self pos.ne'] at a
  have r := (tendsto_const_nhds (x := p)).dist (a.smul hu)
  rw [one_smul, dist_self] at r
  obtain ⟨n,hn,pn,an,rn⟩ := (mesh.and ((mu.eventually (lt_mem_nhds pos)).and
    ((a.eventually_le_const hc).and (r.eventually_le_const he)))).exists
  change 0 < (u n).prof.mu at pn
  refine ⟨_,(u n).scale (div_nonneg pos.le pn.le),?_,by rwa [Step.scale_prof],hn,fun i => ?_⟩
  · rw [Step.scale_prof, Profile.mu_smul, div_mul_cancel₀ _ pn.ne']
  · obtain ⟨z,hz,k⟩ := cov n i
    exact ⟨z,hz, mul_le_mul an k ((u n).nn _) (zero_lt_one.trans hc).le⟩

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good] (w : ℝ)

private lemma polish_aux (E : Level) {p : Profile} (hp : 0 ≤ p)
    {ε C : ℝ} (he : 0 < ε) (hc : 1 < C) :
    ∃ q : Profile, q.Lsc ∧ q.mu = p.mu ∧ dist p q ≤ ε ∧ Free (block T w q) ∧
      ∀ x, ∃ y, CloseTime E ε y x ∧ q x ≤ C * p y := by
  obtain ⟨L,hL⟩ := p.level
  obtain ⟨F,e,l⟩ := exists_ge_ge E L
  obtain ⟨m,s,a,d,len,cov⟩ := step hp (hL.mono l) he hc
  obtain ⟨q,hq,le,eq⟩ := opens s
  have dz : dist s.prof q = 0 := by
    rw [Profile.dist_mass, abs_of_nonneg (sub_nonneg.mpr le), Profile.mu_sub,eq,sub_self]
  refine ⟨q,hq,eq.trans a, (dist_triangle ..).trans ((add_le_add d dz.le).trans_eq (add_zero _)), ?_,?_⟩
  · have e : block T w s.prof = block T w q := by
      funext n
      refine dist_le_zero.mp ((T.dist_kernel_le _
        ((Profile.right_nonneg ..).mpr s.prof_nonneg)
        ((Profile.right_nonneg ..).mpr hq.nonneg)).trans ?_)
      rw [← Profile.dist_mass, Profile.dist_right, dz]
    rw [← e]
    exact T.low_step s w
  · intro x
    have hx := m.mem_stripe F x
    obtain ⟨y,hy,h⟩ := cov (m.index F x)
    refine ⟨y, CloseTime.mono ?_ e len,(le x).trans ((s.prof_on hx).trans_le h)⟩
    replace hx := subset_closure hx
    rw [Stripe.mem_closure] at hx hy
    refine ⟨?_,hy.2.trans hx.2.symm⟩
    rw [abs_le, ← m.stripe_len (m.index F x), Stripe.len]
    constructor <;> linarith only [hx.1.1,hx.1.2,hy.1.1,hy.1.2]

lemma polish {p : Profile} (hp : 0 ≤ p) {ε : ℝ} (he : 0 < ε) :
    ∃ q : Profile, q.Lsc ∧ q.mu = p.mu ∧
      dist (T.kernel w p) (T.kernel w q) ≤ ε ∧ Free (block T w q) := by
  obtain ⟨q,hq,a,d,h,_⟩ := polish_aux T w Classical.ofNonempty hp he one_lt_two
  exact ⟨q,hq,a,(T.dist_kernel_le w hp hq.nonneg).trans (by rwa [← Profile.dist_mass]),h⟩

variable {X : A.C} [Neutral X]

private lemma better (t : Test X) {ε} (he : 0 < ε) :
    ∃ s : Test X, s.p.Lsc ∧ s.loss = t.loss ∧ s.radius = t.radius ∧ s.charge = t.charge ∧
      ∀ z, dist (t.rect T w z) (s.rect T w z) ≤ ε := by
  obtain ⟨F,h,g⟩ := t.margin
  obtain ⟨c,hc,lt,b⟩ := g.height
  obtain ⟨k,hk,kh⟩ := exists_between lt
  obtain ⟨a,ha,ak⟩ := exists_between hk
  obtain ⟨η,hη,r⟩ := shrink (mass X) he
  have C : 1 < a/c := (one_lt_div hc).mpr ha
  have pos := zero_lt_one.trans C
  obtain ⟨p,hp,eq,d,_,safe⟩ :=
    polish_aux T w F t.basic.nonneg (lt_min hη (sub_pos.mpr kh)) C
  have mar : Margin t.target.f p t.e := by
    refine ⟨F,k,hc.trans hk,⟨a,hc.trans ha,ak,fun x => ?_⟩,
      fun G z y x hx u B hB le => ?_⟩
    · obtain ⟨v,_,hv⟩ := safe x
      exact hv.trans ((mul_le_mul_of_nonneg_left (b v) pos.le).trans_eq
        (div_mul_cancel₀ _ hc.ne'))
    · obtain ⟨v,cl,hv⟩ := safe x
      refine g.test G z y v (pos_of_mul_pos_right (hx.trans_le hv) pos.le)
        ((((cl.right y).right _).trans u).mono le_rfl ?_) _ hB (le.trans ?_)
      · exact le_sub_iff_add_le.mp (min_le_right ..)
      · gcongr
        exact z.R_pos.le
  refine ⟨⟨t.target,p,hp.toBasic,t.e,t.price,mar⟩,hp,?_,?_,?_,fun z => ?_⟩
  · simp [Test.loss, Test.b, eq]
  · simp [Test.radius, Test.b, eq]
  · funext z; simp [Test.charge, Test.b, eq]
  · rw [Test.rect,Test.rect]; dsimp
    rw [dist_box_left]
    refine (mul_le_mul_of_nonneg ?_ (sub_le_self _ (size_nonneg _)) dist_nonneg
      (mass_nonneg _)).trans r
    refine (T.dist_kernel_le w ((Profile.right_nonneg ..).mpr t.basic.nonneg)
      ((Profile.right_nonneg ..).mpr hp.nonneg)).trans ?_
    rw [← Profile.dist_mass, Profile.dist_right]
    exact (le_min_iff.mp d).1

lemma polish_tests (ts : List (Test X)) {ε} (he : 0 < ε) :
    ∃ us : List (Test X), (∀ t ∈ us, t.p.Lsc) ∧ loss us = loss ts ∧ variance us = variance ts ∧
      bill us = bill ts ∧ ∀ Y, Solution T w us Y → ∃ Z, Solution T w ts Z ∧ dist Z Y ≤ ε := by
  induction ts generalizing ε with
  | nil =>
    exact ⟨[],by simp,rfl,rfl,rfl,fun Y h => ⟨Y,h,by simpa using he.le⟩⟩
  | cons t ts ih =>
    obtain ⟨s,ls,m,n,b,near⟩ := better T w t (half_pos he)
    obtain ⟨us,lu,f,g,k,H⟩ := ih (half_pos he)
    refine ⟨s::us,by simpa using And.intro ls lu,by simp [m,f], by simp [n,g],
      by funext; simp [b,k], ?_⟩
    intro Y hy
    cases hy; rename_i z _ h
    obtain ⟨Z,p,q⟩ := H _ h
    exact ⟨_,.cons _ z p,(dist_inf_le_add ..).trans
      ((add_le_add (near z) q).trans_eq (add_halves _))⟩

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer

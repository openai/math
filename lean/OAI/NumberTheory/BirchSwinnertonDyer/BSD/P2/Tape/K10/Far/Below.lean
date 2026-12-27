module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Lens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

open MeasureTheory

lemma exists_mass (F : Level) {b : ℝ} (hb : 0 ≤ b) :
    ∃ p : Profile, p.Lsc ∧ p.AtLevel F ∧ p.mu = b := by
  let B := FreqBox.testBox 0 0
  have pos := B.mu_pulse_pos F 1
  refine ⟨_,(B.lsc_pulse ..).smul (div_nonneg hb pos.le), (B.atLevel_pulse F 1).smul _, ?_⟩
  rw [Profile.mu_smul, div_mul_cancel₀ _ pos.ne']

variable [Shifts A] [H.Good A] {X : A.C} [Neutral X]

lemma Pay.rank {cap Y : Cut X} {f : TimeAxis → Cut X} {r a : ℝ}
    (hp : Pay cap r (fun n => f (low n)) a)
    (hf : Act f) (hr : 0 ≤ r) (hy : Rational Y) (hle : Y ≤ cap) :
    cutChi Y r ≤ r * size (f 1) + a := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨δ,hd,hd'⟩ := Far.shrink (r+1) he
  obtain ⟨n,S,_,d,h⟩ := (hp.use δ hd).exists
  apply (h Y hy hle).trans
  have g : size (Y ⊓ S) ≤ size (f 1) + δ := by
    rw [← hf.rank (low n)]
    exact (size_mono inf_le_right).trans (sub_le_iff_le_add'.mp ((size_sub_le_dist ..).trans d))
  unfold cutChi
  linarith only [cutDeg_nonpos (Y ⊓ S), hd', mul_le_mul_of_nonneg_left g hr]

section
variable (T : Tape A) [T.Good] (w : ℝ)

lemma kernel_chi_cyl {p : Profile} (hp : p.Lsc)
    {Y : Cut (T.obj w ⊗ X)} (hy : Rational Y) (hle : Y ≤ cylL (T.kernel w p) X) :
    cutChi Y p.nu ≤ 0 := by
  obtain ⟨q,hq,_,hm⟩ := exists_mass Classical.ofNonempty (posPart_nonneg w)
  obtain ⟨C,hC⟩ := p.bounded
  have b := visible_bot X
  have pay := pay_test T w hp (fun x => (le_abs_self _).trans (hC x)) hq.toBasic b
    Cheap.bot le_rfl one_pos (by simp [dirDist])
  have k := (T.kernel_eq_bot_iff w hq.nonneg).mpr (hm ▸ le_posPart _)
  have h := Pay.rank (f := fun z => box (T.kernel w (q.right z)) ⊥) pay
      ((Act.kernel T w hq.nonneg).pair Act.bot)
    (Profile.nu_nonneg hp.nonneg) hy (by rw [box_bot]; exact hle)
  simpa [k,box_bot] using h

lemma kernel_chi {p : Profile} (hp : p.Lsc)
    {Y : Cut (T.obj w)} (hy : Rational Y) (hle : Y ≤ T.kernel w p) :
    cutChi Y p.nu ≤ 0 := by
  have u := rational_top (𝟙_ A.C)
  simpa [cutChi, hy.cutDeg_tensor u, deg_eq_zero] using
    kernel_chi_cyl T w hp (hy.tensor u) (tensorCut_mono hle le_rfl)

lemma kernel_vanish {p : Profile} (hp : p.Lsc) : Hcut (T.kernel w p) p.nu = 0 :=
  le_antisymm (Hcut_le fun _ => kernel_chi T w hp) (Hcut_nonneg ..)
end

namespace Lens
variable (T : Tape A) [T.Good] (w : ℝ) (z : TimeAxis) (F : Level)

omit [Shifts A] [H.Good A] [T.Good] in
lemma tendsto_ξ : Tendsto ξ (focus T w z F) (𝓝 0) := by
  simpa only [fun q : Lens T w z => div_mul_cancel₀ q.ξ (show q.m ≠ 0 from q.pos.ne'),mul_zero] using
    (ratio T w z F).mul (tendsto_m T w z F)

lemma chi :
    Tendsto (fun q => cutChi q.k q.ξ / q.m) (focus T w z F) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun _ ha => .of_forall fun q =>
    (div_nonpos_of_nonpos_of_nonneg (kernel_chi T w q.lsc q.k_rat le_rfl) q.pos.le).trans_lt ha⟩
  have h := half_pos (neg_pos.mpr ha)
  filter_upwards [band_mem h,(tendsto_ξ T w z F).eventually_lt_const h] with q hq e
  rw [lt_div_iff₀ q.pos, cutChi, q.sz]
  have c : -cutDeg q.k ≤ w * q.ξ + -a/2 * q.m := hq.2
  linarith only [c,mul_lt_mul_of_pos_right e q.pos]

lemma cost_lim :
    Tendsto (fun q => -cutDeg q.k / q.m) (focus T w z F) (𝓝 (z.R * w)) := by
  have t := ((ratio T w z F).mul ((tendsto_m T w z F).const_sub w)).sub (chi T w z F)
  rw [sub_zero,sub_zero] at t
  refine t.congr fun q => ?_
  rw [cutChi, q.sz]
  ring

lemma start {B : Cut X} (hb : Rational B) :
    Tendsto (fun q => cutChi (box q.k B) q.ξ / q.m) (focus T w z F)
      (𝓝 (cutDeg B + z.R * (w * size B))) := by
  have t := ((chi T w z F).mul_const (mass X - size B)).add
    (((ratio T w z F).mul_const (w * size B)).const_add (cutDeg B))
  rw [zero_mul, zero_add] at t
  refine t.congr fun q => ?_
  rw [cutChi,cutChi,box_degree q.k_rat hb,box_size,q.mass_obj,q.sz]
  field_simp [show q.m ≠ 0 from q.pos.ne']
  ring
end Lens

open Lens

variable (T : Tape A) [T.Good] (w : ℝ) (z : TimeAxis) {B : Cut X}

private lemma Test.pays (hb : Visible B) (t : Test X) (y : TimeAxis) :
    ∃ a, Tendsto a (deep T w z) (𝓝 (t.b * dirDist B (t.target.f z) + t.loss)) ∧
    ∀ᶠ q in deep T w z,
      Pay (box q.k B) q.ξ (lo (t.rect T w) y) (q.ξ * a q) := by
  obtain ⟨F,h,hf⟩ := t.margin
  let D := dirDist B (t.target.f z) + t.e
  let s := volume.real (Function.support (t.p.right y))
  refine ⟨fun q => D * (t.b + q.height * s),?_,?_⟩
  · rw [show _ + t.loss = D * t.b by unfold loss D; ring]
    simpa using ((((tendsto_height T w z F).mul_const s).const_add t.b).const_mul D).mono_left (deeper F)
  apply (deeper F)
  filter_upwards [near hf.pos, near (Real.log_pos one_lt_two)] with q nh nr
  simp only [lo_def, rect, ← Profile.right_right]
  rw [← mul_assoc, show t.b = (t.p.right y).mu from (Profile.mu_right ..).symm]
  refine pay_test T w q.lsc q.le_height (t.basic.right y) hb (t.target.act.cheap y)
    (add_nonneg (dirDist_nonneg ..) t.price) one_pos ?_
  intro G x hx high b hb' hle
  refine (dirDist_triangle _ (G.bar b (fun _ => t.target.f z)) _).trans ?_
  rw [show D = _ + t.e from rfl, mul_add]
  refine add_le_add (G.dir_bar_const hb'.le hb (t.target.act.visible z)).le ?_
  apply (dirDist_le_dist ..).trans
  apply hf.test G z y (x*y⁻¹) hx _ b hb'
  · have R := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp ((abs_le.mp (nr.radius _ high.ne')).2))
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)] at R
    apply hle.trans
    rw [show 8 * h * z.R = (1+1) * (h+h) * (2 * z.R) by ring]
    have low : (t.p.right y) x ≤ h := by
      obtain ⟨_,_,g,h⟩ := hf.height
      exact (h _).trans g.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add low (nh.height _)) (by norm_num))
      R (Real.exp_pos _).le (by have := hf.pos; positivity)
  · rw [inv_mul_cancel_right]
    exact ⟨nh.radius _ high.ne', nh.colour _ high.ne'⟩

variable {T w} {U : Cut (T.obj w ⊗ X)} {ts : List (Test X)}

private lemma Solution.pays (s : Solution T w ts U) (hb : Visible B) :
    ∃ f, Act f ∧ f 1 = U ∧
    ∃ a, Tendsto a (deep T w z) (𝓝 (toll (bill ts z) B + loss ts)) ∧
    ∀ᶠ q in deep T w z, Pay (box q.k B) q.ξ (fun n => f (low n)) (q.ξ * a q) := by
  induction s with
  | nil =>
    exact ⟨_,Act.top,rfl,fun _ => 0,by simp; exact tendsto_const_nhds,
      .of_forall (fun q => by rw [mul_zero]; exact Pay.top)⟩
  | cons t y _ ih =>
    obtain ⟨f,hf,rfl,a,k,g⟩ := ih
    obtain ⟨b,l,h⟩ := t.pays T w z hb y
    rw [loss_cons, toll_bill, add_add_add_comm]
    refine ⟨_, ((t.rect_act T w).move y).inf hf, by simp, _, l.add k, ?_⟩
    filter_upwards [h,g] with q hq gq
    rw [mul_add]
    exact hq.inf gq

lemma Solution.lower (s : Solution T w ts U) :
    (offer z (bill ts z)).value ⊤ w ≤ size U + loss ts := by
  refine Game.value_le _ fun B hb => ?_
  rw [offer_score]
  rcases le_or_gt w 0 with hw|hw
  · exact (sub_nonpos.mpr ((add_nonpos (div_nonpos_of_nonpos_of_nonneg (cutDeg_nonpos _) z.R_pos.le)
      (mul_nonpos_of_nonpos_of_nonneg hw (size_nonneg _))).trans (toll_nonneg ..))).trans
      (add_nonneg (size_nonneg _) (loss_nn _))
  obtain ⟨f,hf,rfl,a,k,g⟩ := s.pays z hb.rat.visible
  have := deep_ne T z hw
  let F : Level := Classical.ofNonempty
  have h : cutDeg B + z.R * (w * size B) ≤ z.R * (size (f 1) + (toll (bill ts z) B + loss ts)) := by
    refine le_of_tendsto_of_tendsto ((start T w z F hb.rat).mono_left (deeper F))
      (((ratio T w z F).mono_left (deeper F)).mul (k.const_add _)) ?_
    filter_upwards [g] with q hq
    rw [div_mul_eq_mul_div,mul_add]
    exact div_le_div_of_nonneg_right (Pay.rank (f := f) hq hf q.ξpos.le
      (box_rat q.k_rat hb.rat) le_rfl) q.pos.le
  rw [sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ z.R_pos]
  linear_combination h

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer

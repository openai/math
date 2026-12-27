module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Onboard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Damping.Seam

import Mathlib.Analysis.Complex.TaylorSeries

/-!
Boundary flatness for positive delay.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart

open Filter
open scoped Topology

open CategoryTheory CategoryTheory.Limits _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {A B : C}

lemma sixth_room : sixth.Room 0 :=
  ⟨1, zero_lt_one, 1/6, by norm_num, fun _ => by simp [sixth]⟩

lemma continuousOn_center {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    {f : Series A B} (hf : sixth.Single f) :
    ContinuousOn (fun x : 𝕜 => Formal.center f x 1) {x | ‖x‖ ≤ 1} :=
  _root_.continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun _ =>
    (hf.test _).tendsto_center sixth_room (fun x => by rw [Real.exp_zero]; exact x.property)
      continuous_subtype_val.continuousAt tendsto_const_nhds)

lemma continuousOn_eval {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    {f : Series A B} (hf : sixth.Single f) :
    ContinuousOn (Formal.eval f) {x : 𝕜 | ‖x‖ ≤ 1} := by
  intro x hx
  simpa [ContinuousWithinAt] using Formal.tendsto_iff.mp (continuousOn_center hf x hx) 0

private lemma pulse (t : ℝ) {w : ℝ} (hw : ‖w‖ < 1) :
    HasSum (fun n => w^n * (q 1 n).eval t) (Complex.exp (-t * g 1 w)).re := by
  let f (z : ℂ) := Complex.exp (-t * g 1 z)
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz =>
    ((analyticAt_const.mul (analyticAt_g _ (by simpa using hz))).cexp
      ).differentiableAt.differentiableWithinAt
  have h : HasSum (fun n => Complex.ofReal (w^n * (q 1 n).eval t)) (f w) := by
    refine (Complex.hasSum_taylorSeries_on_ball hf (by simpa)).congr_fun fun n => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_pow,eval_q]
    dsimp [f]
    ring
  exact Complex.reCLM.hasSum h

variable [Linear ℝ C] [CostLinear ℝ C]

lemma gev_static (A : C) {t : ℝ} (ht : 0 < t) :
    sixth.Single (tilt (-t) (𝟙 (Formal.of A))) :=
  Damping.Test.single (tilt_static (fun _ => 0) (fun _ => A) (fun _ => t) t ht (fun _ => le_rfl)) ()

private lemma static_head (A : C) {t : ℝ} (ht : 0 < t) :
    Formal.eval (tilt (-t) (𝟙 (Formal.of A))) (1:ℝ) = 0 := by
  let w (x : ℝ) := 1 - 2/(x+1)
  have hx : ∀ᶠ x in atTop, ‖w x‖ < 1 ∧ g 1 (w x) = phi x := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have : 2/(x+1) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    refine ⟨by rw [Real.norm_eq_abs, abs_lt]; dsimp [w]; constructor <;>
      linarith [show 0 < 2/(x+1) by positivity], ?_⟩
    rw [g, Complex.ofReal_one,one_mul]
    congr 1; norm_cast; dsimp [w]; field_simp; ring
  have hw : Tendsto w atTop (𝓝[{x | ‖x‖ ≤ 1}] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,hx.mono fun _ h => h.1.le⟩
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_id))
  have he : Tendsto (fun x : ℝ => Complex.exp (-t * phi x)) atTop (𝓝 0) := by
    have hp : Tendsto (fun x : ℝ => (phi x).re) atTop atTop :=
      tendsto_atTop_mono (fun x => re_phi_lower x) (by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-3:ℝ) tendsto_id)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Complex.norm_exp,Function.comp_def] using Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hp.const_mul_atTop ht))
  have hsm : Tendsto (fun x : ℝ => (Complex.exp (-t * phi x)).re • 𝟙 A) atTop (𝓝 0) := by
    simpa using ((Complex.continuous_re.tendsto 0).comp he).smul (tendsto_const_nhds (x := 𝟙 A))
  refine tendsto_nhds_unique ((continuousOn_eval (gev_static A ht) 1 (by simp)).tendsto.comp hw)
    (hsm.congr' ?_)
  filter_upwards [hx] with x hx
  dsimp only [Function.comp_apply]
  rw [← hx.2,tilt, Category.id_comp, neg_neg]
  exact (((pulse t hx.1).smul_const (𝟙 A)).congr_fun
    (fun k => by rw [subst, moment_time, smul_smul])).tsum_eq.symm

lemma flat_static (A : C) {t : ℝ} (ht : 0 < t) :
    Formal.center (tilt (-t) (𝟙 (Formal.of A))) (1:ℝ) 1 = 0 := by
  apply Formal.ext
  intro n
  change _ = 0
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [Formal.center_apply_zero, static_head _ ht]
    have hg := gev_static A (half_pos ht)
    have e := tilt_comp (-(t/2)) (-(t/2)) (𝟙 (Formal.of A)) (𝟙 _)
    rw [Category.id_comp, show -(t/2)+-(t/2) = -t by ring] at e
    rw [e, hg.center_comp hg sixth_room (by simp), Formal.comp_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases show p.1 < n ∨ p.2 < n by omega with hl|hl
    · rw [ih p.1 hl (half_pos ht), zero_comp]
    · rw [ih p.2 hl (half_pos ht), comp_zero]

lemma flat (f : Series A B) {b : ℝ} (hb : 0 < b) (hf : sixth.Single (tilt b f)) :
    sixth.Single (subst 1 f) ∧ Formal.center (subst 1 f) (1:ℝ) 1 = 0 := by
  have e := tilt_comp b (-b) f (𝟙 _)
  rw [Category.comp_id, add_neg_cancel, tilt, neg_zero, Formal.time_zero,
    show f ≫ (1 : CategoryTheory.End (Formal.of B)) = f from Category.comp_id _] at e
  rw [e, hf.center_comp (gev_static B hb) sixth_room (by simp), flat_static B hb, comp_zero]
  exact ⟨hf.comp (gev_static B hb), rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart

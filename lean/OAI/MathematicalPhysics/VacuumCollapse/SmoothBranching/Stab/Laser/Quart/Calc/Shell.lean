module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc.Calc
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cutoff integrals and flux

IBP and limits on cutoff shells for the K5 quartic calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open Sm

attribute [local irreducible] Sm.toFun md

section
open Extensions
variable (n : ℕ) (l : List (Fin 3))

def invScale (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹

def cut : List (Fin 3) → V 3 → ℝ
 | [] => fun x ↦ Real.smoothTransition (2 - rad x ^ 2)
 | i :: l => pd i (cut l)

def weight (n : ℕ) (l : List (Fin 3)) (x : V 3) : ℝ :=
  invScale n ^ l.length * cut l (invScale n • x)

lemma cut_sm : ContDiff ℝ ∞ (cut l) := by
  induction l with
  | nil => exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_sq_rad)
  | cons i l ih => exact ih.pd i (by simp)

lemma weight_sm : ContDiff ℝ ∞ (weight n l) :=
  contDiff_const.mul ((cut_sm l).comp (by fun_prop))

lemma pd_weight (i : Fin 3) : pd i (weight n l) = weight n (i :: l) := by
  funext x
  change pd i (fun x ↦ (_ : ℝ) • cut l (invScale n • x)) x = _
  rw [pd_fun_const_smul, pd, fderiv_comp_smul, _root_.smul_apply, weight, cut,
    List.length_cons, pow_succ, mul_assoc]
  rfl

lemma cut_small (x : V 3) (hx : rad x < 1) :
    cut l x = if l = [] then 1 else 0 := by
  induction l generalizing x with
  | nil =>
    rw [ite_eq_left rfl, cut]
    exact Real.smoothTransition.one_of_one_le (by nlinarith [rad_nonneg x])
  | cons i l ih =>
    rw [cut, ite_eq_right (by simp)]
    have e : cut l =ᶠ[𝓝 x] (fun _ ↦ if l = [] then 1 else 0) :=
      (continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono ih
    rw [e.pd_eq, pd_const]

lemma cut_large (x : V 3) (hx : 2 < rad x) : cut l x = 0 := by
  induction l generalizing x with
  | nil =>
    rw [cut]
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  | cons i l ih =>
    have e : cut l =ᶠ[𝓝 x] (fun _ ↦ 0) :=
      (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono ih
    rw [cut, e.pd_eq, pd_const]

lemma rad_scale (x : V 3) :
    rad (invScale n • x) = (n + 1 : ℝ)⁻¹ * rad x := by
  rw [rad_smul, invScale, abs_of_pos (by positivity)]

lemma weight_small (x : V 3) (hx : rad x < n + 1) :
    weight n l x = if l = [] then 1 else 0 := by
  have h : rad (invScale n • x) < 1 := by
    rw [rad_scale, inv_mul_lt_iff₀ (by positivity), mul_one]; exact hx
  rw [weight, cut_small _ _ h]
  split_ifs with he
  · simp [he]
  · exact mul_zero _

lemma weight_large (x : V 3) (hx : (n + 1) * 2 < rad x) : weight n l x = 0 := by
  have h : 2 < rad (invScale n • x) := by
    rw [rad_scale, lt_inv_mul_iff₀ (by positivity)]; exact hx
  rw [weight, cut_large _ _ h, mul_zero]

lemma integ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → E} (hf : Continuous f) : Integrable (fun x ↦ weight n l x • f x) := by
  refine ((weight_sm n l).continuous.smul hf).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_rad_le ((n + 1) * 2)) ?_
  intro x h
  contrapose! h
  rw [Set.mem_ofPred_eq, not_le] at h
  exact Function.notMem_support.mpr (by change weight n l x • f x = _; rw [weight_large _ _ _ h, zero_smul])

/-- Integration against a growing cutoff or its derivatives, list indexing those
derivatives. -/
public def shell (n : ℕ) (l : List (Fin 3)) : Wave →ₗ[ℝ] ℂ where
  toFun f := ∫ x, weight n l x • f x
  map_add' f g := by
    simp only [add_apply, smul_add]
    exact integral_add (integ n l f.smooth.continuous) (integ n l g.smooth.continuous)
  map_smul' c f := by
    simp only [Sm.smul_apply, smul_comm _ c, integral_smul, RingHom.id_apply]

lemma shell_eq (f : Wave) : shell n l f = ∫ x, weight n l x • f x := rfl

public lemma shell_star (f : Wave) :
    shell n l (star f) = star (shell n l f) := by
  rw [shell_eq, shell_eq, Complex.star_def, ← integral_conj]
  simp

lemma shell_re (f : Wave) :
    (shell n l f).re = ∫ x, weight n l x • (f x).re := by
  rw [shell_eq]; simpa using (integral_re (integ n l f.smooth.continuous)).symm

public lemma shell_pd (f : Wave) (i : Fin 3) :
    shell n l (diffOp i f) = -shell n (i :: l) f := by
  have h (g : Wave) := integ n l g.smooth.continuous
  have h1 : Integrable (fun x ↦ pd i (weight n l) x • f x) := by
    rw [pd_weight]; exact integ n _ f.smooth.continuous
  rw [shell_eq, shell_eq, ← pd_weight]
  have h2 := h (diffOp i f)
  simp only [diffOp_apply] at h2 ⊢
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    h1 h2 (h f)
    (fun x _ ↦ (weight_sm n l).differentiable (by simp) x) (fun x _ ↦ f.diff x)

public lemma shell_move (f g : Wave) (i : Fin 3) :
    shell n l (f * diffOp i g) =
      -shell n l (diffOp i f * g) - shell n (i :: l) (f * g) := by
  have h := shell_pd n l (f * g) i
  rw [diffOp_mul, map_add] at h
  rw [sub_eq_add_neg, ← h, neg_add_cancel_left]

public lemma shell_box (k : ℤ) (f g : Wave) :
    shell n l (f * box (md k) g) =
      shell n l (box (md k) f * g) +
        ∑ i : Fin 3, ((2 : ℝ) • shell n (i :: l) (diffOp i f * g) +
          shell n (i :: i :: l) (f * g)) := by
  rw [box_eq_spatial, box_eq_spatial, mul_add, add_mul, map_add, map_add,
      Finset.mul_sum, Finset.sum_mul, map_sum, map_sum, add_assoc, ← Finset.sum_add_distrib]
  simp only [md_zero, md_succ]
  refine congrArg₂ (· + ·) (congrArg (shell n l) (by ring)) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [shell_move, shell_move, shell_move, two_smul ℝ]
  abel

@[expose] public def dx (i : Fin 3) : DW →ₗ[ℝ] DW := varMap (diffOp i)

@[simp] public lemma part_dx (i : Fin 3) (j : Bool) (f : DW) :
    part j (dx i f) = diffOp i (part j f) := part_varMap _ _ _

public lemma kd_succ (k : ℤ) (i : Fin 3) :
    kd k i.succ = dx i := congrArg varMap (md_succ k i)

public lemma part_box_kd (k : ℤ) (j : Bool) (f : DW) :
    part j (box (kd k) f) = box (md k) (part j f) := part_box _ _ _

public def vshell (n : ℕ) (l : List (Fin 3)) : DW →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((shell n l).comp (part true))

public lemma vshell_eq (f : DW) : vshell n l f = (shell n l (part true f)).re := by
  exact Eq.trans rfl rfl

public lemma vshell_star (f : DW) : vshell n l (star f) = vshell n l f := by
  rw [vshell_eq, vshell_eq, part_star, shell_star]
  rfl

public lemma vshell_box (k : ℤ) (f g : DW) :
    vshell n l (f * box (kd k) g) =
      vshell n l (box (kd k) f * g) +
        ∑ i : Fin 3, (2 * vshell n (i :: l) (dx i f * g) + vshell n (i :: i :: l) (f * g)) := by
  simp only [vshell_eq, var_mul, part_box_kd, part_dx, map_add, shell_box, Complex.add_re,
    Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_add, Finset.sum_add_distrib]
  abel

/-! ## Shell limits -/

def factor (l : List (Fin 3)) (x : V 3) : ℝ :=
  ((1 + rad x)^l.length)⁻¹

lemma factor_cont : Continuous (factor l) :=
  ((continuous_const.add continuous_rad).pow _).inv₀ fun x ↦ by
    change (1 + rad x)^_ ≠ 0
    have := rad_nonneg x
    positivity

lemma factor_decay : Decay (-l.length) (factor l) := by
  refine (Decay.rpow _).of_le ?_
  filter_upwards [rad_far.eventually (eventually_gt_atTop 0)] with x hx
  rw [factor, Real.norm_of_nonneg (by positivity), Real.rpow_neg hx.le, Real.rpow_natCast,
      Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le (by linarith) _)

lemma weight_bound : ∃ C : ℝ, ∀ n x, ‖weight n l x‖ ≤ C * ‖factor l x‖ := by
  obtain ⟨c, hc⟩ := (isCompact_rad_le 2).exists_bound_of_continuousOn
    (cut_sm l).continuous.continuousOn
  have hc0 := (norm_nonneg _).trans (hc 0 (by simp))
  refine ⟨3^l.length * c, fun n x ↦ ?_⟩
  rcases lt_or_ge ((n + 1 : ℝ) * 2) (rad x) with hx | hx
  · rw [weight_large _ _ _ hx, norm_zero]; positivity
  have hd : 0 < (n + 1 : ℝ) := by positivity
  have hy : rad (invScale n • x) ≤ 2 := by
    rw [rad_scale, inv_mul_le_iff₀ hd]
    exact hx
  have h1 : 0 < invScale n := inv_pos.mpr hd
  have h2 : 0 < 1 + rad x := by linarith [rad_nonneg x]
  rw [factor, norm_inv, Real.norm_of_nonneg (pow_nonneg h2.le _), mul_comm _ (_⁻¹), le_inv_mul_iff₀ (by positivity),
      weight, norm_mul, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) (hc _ hy) (norm_nonneg _) (by positivity)
  rw [invScale, mul_inv_le_iff₀ hd]
  linarith

lemma weight_eventually (x : V 3) :
    ∀ᶠ n in atTop, weight n l x = if l = [] then 1 else 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (rad x))] with n hn
  exact weight_small _ _ _ (by linarith)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : V 3 → E}

lemma limit_aux (hc : Continuous u) (hu : Integrable (fun x ↦ factor l x • u x)) :
    Tendsto (fun n ↦ ∫ x, weight n l x • u x) atTop
      (𝓝 (if l = [] then ∫ x, u x else 0)) := by
  have he : (if l = [] then ∫ x, u x else 0) = ∫ x, (if l = [] then (1 : ℝ) else 0) • u x := by
    split_ifs <;> simp
  rw [he]
  obtain ⟨C, hC⟩ := weight_bound l
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (integ n l hc).aestronglyMeasurable) (hu.norm.const_mul C)
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · rw [norm_smul, norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [weight_eventually l x] with _ e
    rw [e]

lemma limit_decay (hl : l ≠ []) {a : ℝ} (hc : Continuous u) (hu : Decay a u)
    (ha : a - l.length < -3) :
    Tendsto (fun n ↦ ∫ x, weight n l x • u x) atTop (𝓝 0) := by
  simpa [hl] using limit_aux l hc (((factor_decay l).smul hu).integrable (by linarith)
    ((factor_cont l).smul hc).locallyIntegrable)

end

variable {f g : Wave}

public lemma shell_integrable (hf : Integrable f.toFun) :
    Tendsto (fun n ↦ shell n [] f) atTop (𝓝 (∫ x, f x)) := by
  simpa [shell_eq] using limit_aux [] f.smooth.continuous (by simpa [factor])

public lemma shell_decay (hl : l ≠ []) {a : ℝ} (hf : Decay a f)
    (ha : a - l.length < -3) :
    Tendsto (fun n ↦ shell n l f) atTop (𝓝 0) :=
  limit_decay l hl f.smooth.continuous hf ha

public lemma shell_l2 (hl : l ≠ []) {a : ℝ} (hf : Decay a f) (hg : MemLp g.toFun 2)
    (ha : a - l.length < -3/2) :
    Tendsto (fun n ↦ shell n l (f * g)) atTop (𝓝 0) := by
  have h := ((factor_decay l).smul hf).l2 (by linarith)
    ((factor_cont l).smul f.smooth.continuous)
  have hi : Integrable (fun x ↦ factor l x • (f * g) x) := by
    simp only [mul_apply, ← smul_mul_assoc]
    exact h.integrable_mul hg
  simpa only [shell_eq, ite_eq_right hl] using limit_aux l (f * g).smooth.continuous hi

public lemma shell_exchange (k : ℤ) {z : ℂ} (hf : Decay l.length f)
    (hdf : ∀ i, Decay (l.length - 1) (diffOp i f)) (hg : MemLp g.toFun 2)
    (he : Tendsto (fun n ↦ shell n l (box (md k) f * g)) atTop (𝓝 z)) :
    Tendsto (fun n ↦ shell n l (f * box (md k) g)) atTop (𝓝 z) := by
  simp only [shell_box]
  have h (i : Fin 3) := ((shell_l2 (i :: l) (by simp) (hdf i) hg (by simp; linarith)).const_smul
    (2 : ℝ)).add (shell_l2 (i :: i :: l) (by simp) hf hg (by simp; linarith))
  simpa using he.add (tendsto_finsetSum Finset.univ fun i _ ↦ h i)

public lemma toFun_diffOp (i : Fin 3) (f : Wave) :
    (diffOp i f).toFun = pd i f := funext (diffOp_apply i f)

public lemma shell_exchange_zero (i : Fin 3) (hf : Decay 1 f)
    (hdf : ∀ i, Decay 0 (diffOp i f))
    (hddf : ∀ i, Decay (-1) (diffOp i (diffOp i f))) (hg : MemLp g.toFun 2) :
    Tendsto (fun n ↦ shell n [i] (f * box (md 0) g)) atTop (𝓝 0) := by
  have hb : Decay (-1) (box (md 0) f) := by
    refine (Decay.sum hddf).eq fun x ↦ ?_
    simp [box_md, toFun_diffOp]
  exact shell_exchange _ 0 (by simpa) (by simpa) hg (shell_l2 _ (by simp) hb hg (by norm_num))

public lemma vshell_vdiv (v : EAlg.Ix → DW) (hv : ∀ i, Decay (-3) (part true (v i)).toFun) :
    Tendsto (fun n ↦ vshell n [] (vdiv (kd 0) v)) atTop (𝓝 0) := by
  have h : part true (vdiv (kd 0) v) = vdiv (md 0) (part true ∘ v) := by
    simp only [vdiv, kd, map_sum, part_varDiff, Function.comp_apply]
  simp only [vshell_eq, h, vdiv_md_zero, map_sum, shell_pd, Function.comp_apply]
  simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp (tendsto_finsetSum Finset.univ fun i _ ↦
    (shell_decay [i] (by simp) (hv i.succ) (by norm_num)).neg)

/-! ## Leading flux on spheres -/

def radialGrad (n : ℕ) (d : V 3) (r : ℝ) : ℝ :=
  ∑ i, d i * weight n [i] (r • d)

lemma radial_flux (d : V 3) (hd : rad d = 1) :
    ∫ r in Ioi (0 : ℝ), radialGrad n d r = -1 := by
  let F (r : ℝ) := weight n [] (r • d)
  have h (r : ℝ) : HasDerivAt F (radialGrad n d r) r := by
    have hw := ((weight_sm n []).differentiable (by simp) (r • d)).hasFDerivAt
    simpa [fderiv_apply_eq_sum_pd, pd_weight, radialGrad] using!
      hw.comp_hasDerivAt r ((hasDerivAt_id' r).smul_const d)
  have far (r : ℝ) (hr : (n + 1) * 2 < ‖r‖) (l) : weight n l (r • d) = 0 :=
    weight_large n l _ (by rw [rad_smul, hd, mul_one]; exact hr)
  have h0 : F 0 = 1 := by
    dsimp [F]; rw [zero_smul, weight_small, ite_eq_left rfl]
    rw [rad_zero]; positivity
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (fun r _ ↦ h r), h0, zero_sub]
  · have hc : Continuous (radialGrad n d) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul <|
        (weight_sm n [i]).continuous.comp (continuous_id.smul continuous_const)
    refine (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall 0 ((n + 1) * 2)) ?_)).integrableOn
    intro r hr
    rw [mem_closedBall_zero_iff]
    by_contra! hr'
    exact hr (by simp [radialGrad, far r hr'])
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ((n + 1 : ℝ) * 2)] with r hr
    exact (far r (hr.trans_le (le_abs_self _)) []).symm

variable {H : V 3 → ℝ}

def leadFlow (H : V 3 → ℝ) (i : Fin 3) (x : V 3) : ℝ :=
  (1 - cut [] x) * ((rad x)⁻¹ ^ 2 * dir x i * H (dir x))

lemma lead_cont (hc : ∀ d, rad d = 1 → ContinuousAt H d)
    (i : Fin 3) : Continuous (leadFlow H i) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [continuous_rad.continuousAt.eventually
      (gt_mem_nhds (show rad (0 : V 3) < 1 by simp))] with x hx
    simp [leadFlow, cut_small _ _ hx]
  have hd := (differentiableAt_dir hx).continuousAt
  exact (continuousAt_const.sub (cut_sm []).continuous.continuousAt).mul
    ((((continuous_rad.continuousAt.inv₀ (rad_eq_zero.not.mpr hx)).pow _).mul
      (continuousAt_pi.mp hd i)).mul ((hc _ (rad_dir hx)).comp hd))

lemma lead_radial (hn : 2 ≤ n) (d : V 3) (hd : rad d = 1) (r : ℝ) (hr : 0 < r) (H : V 3 → ℝ) :
    r^2 * ∑ i, weight n [i] (r • d) * leadFlow H i (r • d) = radialGrad n d r * H d := by
  rw [radialGrad, Finset.mul_sum, Finset.sum_mul]
  have e : rad (r • d) = r := by rw [rad_smul, hd, abs_of_pos hr, mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_or_ge 2 r with hr' | hr'
  · rw [leadFlow, e, cut_large _ _ (by rw [e]; exact hr'), dir_smul hr, dir_eq hd]
    field_simp
    ring
  · have hz : rad (r • d) < n + 1 := by
      rw [e]; linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
    rw [weight_small _ _ _ hz, ite_eq_right (by simp)]
    simp

lemma polar {u : V 3 → ℝ} (hu : Integrable u) :
    ∫ x, u x = ∫ d, ∫ r in Ioi (0 : ℝ), r^2 * u (r • d) ∂volume ∂roundArea 3 := by
  have h := Round.polar (n := 3)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hu.1),
      integral_prod_symm _ ?_]
  · simp only [Round.integral_radial, smul_eq_mul]
  · exact h.integrable_comp_of_integrable hu

lemma leading (hn : 2 ≤ n) (hc : ∀ d, rad d = 1 → ContinuousAt H d) :
    ∑ i, ∫ x, weight n [i] x • leadFlow H i x = -∫ d, H d ∂roundArea 3 := by
  have hi (i : Fin 3) := integ n [i] (lead_cont hc i)
  rw [← integral_finsetSum _ (fun i _ ↦ hi i), polar (integrable_finsetSum _ fun i _ ↦ hi i),
      ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Round.ae_unit] with d hd
  change (∫ _ in _, _) = -H d
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ lead_radial n hn d hd r hr H),
      integral_mul_const, radial_flux n d hd, neg_one_mul]

public lemma flux_limit (v : Fin 3 → DW) (hc : ∀ d, rad d = 1 → ContinuousAt H d)
    (hv : ∀ i, Decay (-3) (fun x ↦
      (part true (v i) x).re - (rad x)⁻¹ ^ 2 * dir x i * H (dir x))) :
    Tendsto (fun n ↦ ∑ i, vshell n [i] (v i)) atTop (𝓝 (-∫ d, H d ∂roundArea 3)) := by
  have hi (i : Fin 3) :
      Tendsto (fun n ↦ vshell n [i] (v i) - ∫ x, weight n [i] x • leadFlow H i x) atTop (𝓝 0) := by
    have hc' : Continuous (fun x ↦ (part true (v i) x).re) :=
      Complex.continuous_re.comp (part true (v i)).smooth.continuous
    refine (limit_decay [i] (by simp) (hc'.sub (lead_cont hc i)) ((hv i).congr ?_)
      (by norm_num)).congr ?_
    · filter_upwards [rad_far.eventually (eventually_gt_atTop 2)] with x hx
      simp [leadFlow, cut_large _ _ hx]
    · intro n
      rw [vshell_eq, shell_re, ← integral_sub (integ _ _ hc') (integ _ _ (lead_cont hc i))]
      simp only [Pi.sub_apply, smul_sub]
  have ht := tendsto_finsetSum Finset.univ (fun i _ ↦ hi i)
  simp only [Finset.sum_const_zero, Finset.sum_sub_distrib] at ht
  have ht' := ht.add_const (-∫ d, H d ∂roundArea 3)
  rw [zero_add] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [leading n hn hc, sub_add_cancel]

end

/-! ## Covariance far orders -/

@[expose] public section

open EAlg EAlg.Palatini

variable {y : V 3 → ℝ} {f g : DW} {a b : ℝ} {k l : ℤ}

def rest (f : Wave) : DW :=
  withVar fun j ↦ if j then 0 else f

@[simp] lemma base_rest (f : Wave) : part false (rest f) = f := part_withVar _ _
@[simp] lemma var_rest (f : Wave) : part true (rest f) = 0 := part_withVar _ _

@[simp] lemma part_rest_mul (j : Bool) (f : Wave) (g : DW) :
    part j (rest f * g) = f * part j g := by
  cases j
  · rw [base_mul, base_rest]
  · rw [var_mul, base_rest, var_rest]; simp

lemma dx_rest (i : Fin 3) (f : Wave) :
    dx i (rest f) = rest (diffOp i f) :=
  var_ext fun j ↦ by cases j <;> simp

lemma kd_zero (k : ℤ) (f : DW) :
    kd k 0 f = rest (konst (Complex.I * k)) * f := by
  apply var_ext; intro
  rw [part_rest_mul, kd, part_varDiff, md_zero]

lemma dx_mul (i : Fin 3) (f g : DW) :
    dx i (f * g) = dx i f * g + f * dx i g := by
  rw [← kd_succ 0]; exact (md_leibniz (zero_add 0)).var i.succ f g

lemma dx_star (i : Fin 3) (f : DW) : dx i (star f) = star (dx i f) :=
  var_ext fun j ↦ by simp [diffOp_star]

def ev (j : Bool) (x : V 3) : DW →ₗ[ℝ] ℂ :=
  (evalL x).comp (part j)

lemma ev_def (j : Bool) (x : V 3) (f : DW) : ev j x f = part j f x := rfl

lemma ev_star (j : Bool) (x : V 3) (f : DW) : ev j x (star f) = star (ev j x f) := by
  simp only [ev_def, part_star, star_apply]

lemma ev_mul (x : V 3) (f g : DW) :
    ev false x (f * g) = ev false x f * ev false x g := by
  simp only [ev_def, base_mul, mul_apply]

lemma ev_rest (j : Bool) (x : V 3) (f : Wave) (g : DW) :
    ev j x (rest f * g) = f x * ev j x g := by
  simp only [ev_def, part_rest_mul, mul_apply]

def shift (y : V 3 → ℝ) (k : ℤ) (x : V 3) : DW →ₗ[ℝ] ℂ :=
  ev true x - (Complex.I * (y x : ℂ) * k) • ev false x

lemma shift_def (y : V 3 → ℝ) (k : ℤ) (x : V 3) (f : DW) :
    shift y k x f = ev true x f - Complex.I * y x * k * ev false x f := rfl

lemma shift_zero (y : V 3 → ℝ) (x : V 3) : shift y 0 x = ev true x := by
  simp [shift]

lemma shift_star (y : V 3 → ℝ) (k : ℤ) (x : V 3) (f : DW) :
    shift y (-k) x (star f) = star (shift y k x f) := by
  simp [shift_def, ev_star]

lemma shift_mul (y : V 3 → ℝ) (k l : ℤ) (x : V 3) (f g : DW) :
    shift y (k + l) x (f * g) =
      shift y k x f * ev false x g + ev false x f * shift y l x g := by
  simp only [shift_def, Int.cast_add, ev_def, base_mul, var_mul, add_apply, mul_apply]
  ring

lemma shift_rest (y : V 3 → ℝ) (k : ℤ) (x : V 3) (f : Wave) (g : DW) :
    shift y k x (rest f * g) = f x * shift y k x g := by
  simp only [shift_def, ev_rest]
  ring

def Far (a : ℝ) (f : DW) : Prop :=
  ∀ j, Decay a (fun x ↦ ev j x f)

/-- Far order with extra decay of covariant variation. -/
structure Cov (y : V 3 → ℝ) (k : ℤ) (a : ℝ) (f : DW) : Prop where
  far : Far a f
  gain : Decay (a - 1) (fun x ↦ shift y k x f)

lemma Far.zero : Far a 0 := by
  intro; simp [Decay.zero]

lemma Far.add (hf : Far a f) (hg : Far a g) : Far a (f + g) :=
  fun j ↦ ((hf j).add (hg j)).eq fun _ ↦ (map_add _ _ _).symm

lemma Far.smul (hf : Far a f) (c : ℝ) : Far a (c • f) :=
  fun j ↦ ((hf j).const_smul c).eq fun _ ↦ (map_smul _ _ _).symm

lemma Far.star (hf : Far a f) : Far a (star f) :=
  fun j ↦ (hf j).star.eq fun _ ↦ (ev_star _ _ _).symm

lemma Far.mono (hf : Far a f) (h : a ≤ b) : Far b f :=
  fun j ↦ (hf j).mono h

lemma Far.mul (hf : Far a f) (hg : Far b g) : Far (a + b) (f * g) := by
  have h (j k) := (hf j).mul (hg k)
  rintro (_|_)
  · simpa only [ev_mul] using h false false
  · simp only [ev_def, var_mul, add_apply, mul_apply]
    exact (h _ _).add (h _ _)

lemma Far.fromRest {f : Wave} (hf : Decay a f) : Far a (rest f) := by
  intro j; cases j <;> simp [ev_def, hf, Decay.zero]

lemma Far.scale (hf : Far a f) (c : ℂ) : Far a (rest (konst c) * f) :=
  fun j ↦ ((hf j).const_smul c).eq fun x ↦ by rw [ev_rest, konst_apply, smul_eq_mul]

lemma Far.part (hf : Far a f) (j : Bool) : Decay a (part j f).toFun := hf j

lemma Far.shift (hf : Far a f) (hy : Decay 0 y) (k : ℤ) :
    Decay a (fun x ↦ shift y k x f) := by
  simp only [shift_def]
  exact (hf true).sub (((((Decay.const Complex.I).mul hy.complex).mul
    (Decay.const (k : ℂ))).mul (hf false)).mono (by simp))

lemma Far.cov (hf : Far a f) (hy : Decay 0 y) (h : a ≤ b - 1) :
    Cov y k b f :=
  ⟨hf.mono (by linarith), (hf.shift hy k).mono h⟩

namespace Cov

lemma zero : Cov y k a 0 := ⟨.zero, by simp [Decay.zero]⟩

lemma add (hf : Cov y k a f) (hg : Cov y k a g) : Cov y k a (f + g) :=
  ⟨hf.far.add hg.far, (hf.gain.add hg.gain).eq fun _ ↦ (map_add _ _ _).symm⟩

lemma scale (hf : Cov y k a f) (c : ℂ) : Cov y k a (rest (konst c) * f) :=
  ⟨hf.far.scale _, (hf.gain.const_smul c).eq fun _ ↦ by rw [shift_rest, konst_apply, smul_eq_mul]⟩

lemma smul (hf : Cov y k a f) (c : ℝ) : Cov y k a (c • f) :=
  ⟨hf.far.smul c, (hf.gain.const_smul c).eq fun _ ↦ (map_smul _ _ _).symm⟩

lemma neg (hf : Cov y k a f) : Cov y k a (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1)

lemma sub (hf : Cov y k a f) (hg : Cov y k a g) : Cov y k a (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma mono (hf : Cov y k a f) (h : a ≤ b) : Cov y k b f :=
  ⟨hf.far.mono h, hf.gain.mono (by linarith)⟩

lemma star (hf : Cov y k a f) : Cov y (-k) a (star f) :=
  ⟨hf.far.star, hf.gain.star.eq fun _ ↦ (shift_star _ _ _ _).symm⟩

lemma mul (hf : Cov y k a f) (hg : Cov y l b g) : Cov y (k + l) (a + b) (f * g) := by
  refine ⟨hf.far.mul hg.far, ?_⟩
  simp only [shift_mul]
  exact ((hf.gain.mul (hg.far false)).mono (by linarith)).add
    (((hf.far false).mul hg.gain).mono (by linarith))

lemma var (hf : Cov y 0 a f) : Decay (a - 1) (part true f).toFun := by
  simpa only [shift_zero, ev_def] using hf.gain

lemma fromRest {f : Wave} (hf : Decay a f) : Cov y 0 a (rest f) :=
  ⟨.fromRest hf, by simp [shift_zero, ev_def, Decay.zero]⟩

variable {I J : Type} [Fintype I] [Fintype J] {p : I → DW} {q : J → DW}

lemma sum (hp : ∀ i, Cov y k a (p i)) : Cov y k a (∑ i, p i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i _ h ih => rw [Finset.sum_insert h]; exact (hp i).add ih

lemma lin₀ (hp : ∀ i, Cov y k a (p i)) (L : I → ℝ) : Cov y k a (lin₀ L p) :=
  sum fun i ↦ (hp i).smul _

lemma bil₀ (hp : ∀ i, Cov y k a (p i)) (hq : ∀ j, Cov y l b (q j)) (B : I × J → ℝ) :
    Cov y (k + l) (a + b) (bil₀ B p q) :=
  lin₀ (fun ij : I × J ↦ (hp ij.1).mul (hq ij.2)) B

end Cov

structure CovJet (y : V 3 → ℝ) (k : ℤ) (a : ℝ) (f : DW) : Prop where
  val : Cov y k a f
  grad : ∀ i, Cov y k a (dx i f)

namespace CovJet

lemma zero : CovJet y k a 0 := ⟨.zero, fun _ ↦ by rw [map_zero]; exact .zero⟩

lemma add (hf : CovJet y k a f) (hg : CovJet y k a g) : CovJet y k a (f + g) :=
  ⟨hf.val.add hg.val, fun i ↦ by rw [map_add]; exact (hf.grad i).add (hg.grad i)⟩

lemma mono (hf : CovJet y k a f) (h : a ≤ b) : CovJet y k b f :=
  ⟨hf.val.mono h, fun i ↦ (hf.grad i).mono h⟩

lemma smul (hf : CovJet y k a f) (c : ℝ) : CovJet y k a (c • f) :=
  ⟨hf.val.smul _, fun i ↦ by rw [map_smul]; exact (hf.grad i).smul _⟩

lemma star (hf : CovJet y k a f) : CovJet y (-k) a (star f) :=
  ⟨hf.val.star, fun i ↦ by rw [dx_star]; exact (hf.grad i).star⟩

lemma mul (hf : CovJet y k a f) (hg : CovJet y l b g) : CovJet y (k + l) (a + b) (f * g) := by
  refine ⟨hf.val.mul hg.val, fun i ↦ ?_⟩
  rw [dx_mul]
  exact ((hf.grad i).mul hg.val).add (hf.val.mul (hg.grad i))

lemma mode (hf : CovJet y k a f) (i : Ix) : Cov y k a (kd k i f) := by
  cases i using Fin.cases
  · rw [kd_zero]; exact hf.val.scale _
  · rw [kd_succ]; exact hf.grad _

lemma sum {I : Type} [Fintype I] {p : I → DW} (hp : ∀ i, CovJet y k a (p i)) :
    CovJet y k a (∑ i, p i) :=
  ⟨Cov.sum fun i ↦ (hp i).val, fun i ↦ by rw [map_sum]; exact Cov.sum fun j ↦ (hp j).grad i⟩

lemma conn {p : Ten DW} (hp : ∀ i, CovJet y k a (p i)) (ij) :
    Cov y k a (conn (kd k) p ij) := by
  have h (s : ConnIx) : Cov y k a (grade (kd k) p s) := (hp s.2).mode s.1
  exact (Cov.lin₀ h (invCoeff ij)).neg

end CovJet

section

lemma Cov.reindex (hf : Cov y k a f) (hk : k = l) (ha : a ≤ b) : Cov y l b f :=
  hk ▸ hf.mono ha

lemma Cov.mom {p : Ten DW} {q : Conn DW}
    (hp : ∀ i, Cov y k a (p i)) (hq : ∀ j, Cov y l b (q j)) (r) :
    Cov y (k + l) (a + b) (mom p q r) :=
  Cov.bil₀ hp hq (momCoeff r)

lemma Cov.pairC {p : Ten DW} {q : Conn DW}
    (hp : ∀ i, Cov y k a (p i)) (hq : ∀ j, Cov y l b (q j)) (i) :
    Cov y (k + l) (a + b) (pair p (slice (cOp q) i)) :=
  Cov.sum fun j ↦ Cov.sum fun k ↦ (hp (ix j k)).mul (Cov.lin₀ hq (invCoeff (i, ix j k)))

lemma Cov.N {p q : Ten DW}
    (hp : ∀ i, CovJet y k a (p i)) (hq : ∀ j, CovJet y l b (q j)) (i) :
    Cov y (k + l) (a + b) (N (kd k) (kd l) p q i) :=
  ((Cov.mom (fun i ↦ (hp i).val) (CovJet.conn hq) i).add
    ((Cov.mom (fun i ↦ (hq i).val) (CovJet.conn hp) i).reindex
      (add_comm ..) (add_comm ..).le)).smul (1/2)

lemma Channel.current_cov (s : Channel) {p q h : Ten DW}
    (hp : ∀ i, CovJet y 1 (-1) (p i)) (hq : ∀ i, CovJet y 1 (-1) (q i))
    (hh : ∀ i, CovJet y s.k 0 (h i)) (j) :
    Cov y 0 (-2) (s.testCurrent p q h j) := by
  have hm i : CovJet y s.sign (-1) (s.mate p i) := by
    cases s
    · exact hp i
    · exact (hp i).star
  have hn i : Cov y s.k 0 (s.n₂ p i) :=
    ((Cov.N hp hm i).mono (by norm_num : (-1:ℝ) + -1 ≤ 0)).smul s.weight
  have ha i : Cov y s.k 0 (s.A₂ p h i) :=
    (CovJet.conn hh i).sub (Cov.lin₀ hn (invCoeff i))
  have hr i : CovJet y (-s.sign) (-1) (star (s.mate p) i) := (hm i).star
  have ht i : CovJet y (-1) (-1) (star q i) := (hq i).star
  have hw i : Cov y 1 (-1)
      (cross (kd (-s.sign)) (star (s.mate p)) h (s.A₂ p h) i) :=
    ((Cov.mom (fun i ↦ (hr i).val) ha i).reindex
        (by unfold Channel.k; omega) (by norm_num)).add
      ((Cov.mom (fun i ↦ (hh i).val) (CovJet.conn hr) i).reindex
        (by unfold Channel.k; omega) (by norm_num))
  unfold Channel.testCurrent current
  rw [Pi.sub_apply, Pi.smul_apply]
  exact ((Cov.pairC (fun i ↦ (ht i).val) hw j).reindex (by decide) (by norm_num)).sub
    (((Cov.pairC (fun i ↦ (hh i).val) (Cov.N ht hr) j).reindex
      (by unfold Channel.k; omega) (by norm_num)).smul _)

lemma Channel.current_limit (s : Channel) {p q h : Ten DW}
    (hp : ∀ i, CovJet y 1 (-1) (p i)) (hq : ∀ i, CovJet y 1 (-1) (q i))
    (hh : ∀ i, CovJet y s.k 0 (h i)) :
    Tendsto (fun n ↦ vshell n [] (vdiv (kd 0) (s.testCurrent p q h))) atTop (𝓝 0) :=
  vshell_vdiv _ (fun i ↦ (s.current_cov hp hq hh i).var.mono (by norm_num))

end

/-! ## Leading terms for flux

Two complementary ways to track a field of order `-1`, with decay errors one order
better:

* `incident` gives the leading asymptotic (and says the covariant variation is lower
  order).
* `response` gives the leading asymptotic of the covariant variation.

Both are linear. For opposite modes the variation of the product has leading
asymptotic given by multiplying.
-/

def incident (y : V 3 → ℝ) (k : ℤ) : Tracking DW ℂ (V 3) where
  rel f v := Cov y k (-1) f ∧ Decay (-2) (fun x ↦ ev false x f - v x)
  zero := ⟨.zero, by simp [Decay.zero]⟩
  add hf hg := ⟨hf.1.add hg.1, (hf.2.add hg.2).eq fun _ ↦ by rw [map_add, sub_add_sub_comm]⟩
  smul c _ _ hf := ⟨hf.1.smul c, (hf.2.const_smul c).eq fun _ ↦ by rw [map_smul, smul_sub]⟩

def response (y : V 3 → ℝ) (k : ℤ) (a : ℝ := -1) : Tracking DW ℂ (V 3) where
  rel f v := Far a f ∧ Decay (a - 1) (fun x ↦ shift y k x f - v x)
  zero := ⟨.zero, by simp [Decay.zero]⟩
  add hf hg := ⟨hf.1.add hg.1, (hf.2.add hg.2).eq fun _ ↦ by rw [map_add, sub_add_sub_comm]⟩
  smul c _ _ hf := ⟨hf.1.smul c, (hf.2.const_smul c).eq fun _ ↦ by rw [map_smul, smul_sub]⟩

lemma incident_product (hy : Decay 0 y) (k : ℤ) :
    Tracking.ProdRule (incident y (-k)) (response y k) (response y 0 (-2)) := by
  rintro f g u v ⟨hf, hu⟩ ⟨hg, hv⟩
  have du : Decay (-1) u := by
    refine ((hf.far false).sub (hu.mono (by norm_num))).eq ?_
    intro; rw [sub_sub_cancel]
  refine ⟨(hf.far.mul hg).mono (by norm_num), ?_⟩
  refine ((((hf.gain.mul (hg false)).mono (by norm_num)).add
    ((hu.mul (hg.shift hy k)).mono (by norm_num))).add
    ((du.mul hv).mono (by norm_num))).eq fun x ↦ ?_
  rw [← neg_add_cancel k, shift_mul]
  ring

lemma Cov.response_zero (hf : Cov y k a f) :
    (response y k a).rel f (fun _ ↦ 0) :=
  ⟨hf.far, hf.gain.eq fun _ ↦ (sub_zero _).symm⟩

lemma incident_star {u : V 3 → ℂ} (hf : (incident y k).rel f u) :
    (incident y (-k)).rel (star f) (fun x ↦ star (u x)) :=
  ⟨hf.1.star, hf.2.star.eq fun _ ↦ by rw [star_sub, ev_star]⟩

lemma response_scale {u : V 3 → ℂ} (hf : (response y k a).rel f u) (c : ℂ) :
    (response y k a).rel (rest (konst c) * f) (fun x ↦ c * u x) :=
  ⟨hf.1.scale _, (hf.2.const_smul c).eq fun _ ↦ by rw [shift_rest, konst_apply, smul_eq_mul, mul_sub]⟩

section

variable {I J : Type} [Fintype I] [Fintype J]

lemma shell_box_bil (n : ℕ) (B : I × J → ℝ) (k : ℤ) (p : I → DW) (q : J → DW)
    (hp : ∀ i, box (kd k) (p i) = 0) :
    vshell n [] (bil₀ B p (box (kd k) ∘ q)) =
      2 * (∑ i, vshell n [i] (bil₀ B (dx i ∘ p) q)) +
      ∑ i, vshell n [i, i] (bil₀ B p q) := by
  simp only [bil₀, lin₀, Function.comp_apply, map_sum, map_smul, vshell_box, hp, zero_mul,
    map_zero, zero_add, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_add, mul_left_comm _ (2 : ℝ), Finset.sum_add_distrib]

theorem response_flux (B : I × J → ℝ) (k : ℤ) (hy : Decay 0 y)
    (p : I → DW) (u s : J → DW)
    {G : Fin 3 → V 3 → I → ℂ} {R : V 3 → J → ℂ}
    (H : V 3 → ℝ)
    (hp : ∀ i, box (kd k) (p i) = 0)
    (hpc : ∀ i, Cov y (-k) (-1) (p i))
    (hd : ∀ i, (incident y (-k)).Arr (dx i ∘ p) (G i))
    (hu : (response y k).Arr (u - s) R)
    (hs : ∀ i, Cov y k 0 (s i))
    (hz : ∀ i, Tendsto (fun n ↦ vshell n [i] (bil₀ B (dx i ∘ p) s)) atTop (𝓝 0))
    (hc : ∀ d, rad d = 1 → ContinuousAt H d)
    (he : ∀ i x, x ≠ 0 →
      (bil₀ B (G i x) (R x)).re = (rad x)⁻¹ ^ 2 * dir x i * H (dir x)) :
    Tendsto (fun n ↦ vshell n [] (bil₀ B p (box (kd k) ∘ u))) atTop
      (𝓝 (2 * (-∫ d, H d ∂roundArea 3))) := by
  have huc j : Cov y k 0 (u j) := by
    rw [← sub_add_cancel (u j) (s j)]
    exact ((hu j).1.cov hy (by norm_num)).add (hs j)
  have hcov : Cov y 0 (-1) (bil₀ B p u) :=
    (Cov.bil₀ hpc huc B).reindex (neg_add_cancel k) (by norm_num)
  have hz' (i) : Tendsto (fun n ↦ vshell n [i, i] (bil₀ B p u)) atTop (𝓝 0) := by
    simpa [vshell_eq, Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp
      (shell_decay [i, i] (by simp) hcov.var (by norm_num))
  have hm : Tendsto (fun n ↦ ∑ i, vshell n [i] (bil₀ B (dx i ∘ p) (u - s))) atTop
      (𝓝 (-∫ d, H d ∂roundArea 3)) := by
    apply flux_limit _ hc
    intro i
    refine ((((incident_product hy k).bil₀ B (hd i) hu).2.re).mono (by norm_num)).congr ?_
    filter_upwards [rad_far.eventually (eventually_gt_atTop 0)] with x hx
    rw [Complex.sub_re, he i x (rad_pos_iff.mp hx), shift_zero, ev_def]
  have hm' := hm.add (tendsto_finsetSum Finset.univ fun i _ ↦ hz i)
  simp only [Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib, ← map_add,
    ← bil₀_add_right, sub_add_cancel] at hm'
  simp only [shell_box_bil _ _ _ _ _ hp]
  simpa only [Finset.sum_const_zero, add_zero] using
    (hm'.const_mul 2).add (tendsto_finsetSum Finset.univ fun i _ ↦ hz' i)

end
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.Calc

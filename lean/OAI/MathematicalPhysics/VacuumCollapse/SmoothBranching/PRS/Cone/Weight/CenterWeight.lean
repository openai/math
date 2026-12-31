module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial weights

In the vacuum-core method we work on the *punctured* cylinder throughout,
but weight fields so corrections vanish rapidly as the radius tends to zero.
A weight here is the **permitted size**: `u` in a weighted space means that
`Ω⁻¹ u` is in the ordinary uniformly local space.

We only need radial, nondecreasing weights. In log radius, their logarithms
have bounded derivatives; we parametrize by the slope and additive constant.
The slope determines the weight up to a constant factor. Under translations
we track it to capture e.g. the whole range of intermediate powers appearing
as limits at infinity of a long slow ramp.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Filter Set
open scoped ContDiff Topology FastInstances

/-- Log size parameters on the cylinder axis (use with `Weight.Proper`). -/
structure Weight where
  slope : ℝ → ℝ
  offset : ℝ

namespace Weight
open SmoothBranching.Extensions

def log (Ω : Weight) (t : ℝ) := Ω.offset + ∫ s in (0:ℝ)..t, Ω.slope s

/-- Radial multiplier. At the puncture we use 1 (so an actual unit);
apply `puncture` when needed as a cylinder field. -/
def eval (Ω : Weight) {n : ℕ} (x : V n) :=
  if x = 0 then 1 else Real.exp (Ω.log (Real.log (rad x)))

def val (Ω : Weight) : V 4 → ℝ := Ω.eval

instance : CoeFun Weight (fun _ => V 4 → ℝ) := ⟨val⟩

/-- Normalized gradient of log-weight, `r ∂Ω / Ω`. -/
def omega (Ω : Weight) (x : V 4) : V 4 :=
  Ω.slope (Real.log (rad x)) • dir x

attribute [irreducible] log eval omega

def slide (Ω : Weight) (a : ℝ) : Weight :=
  ⟨fun t => Ω.slope (a+t), Ω.log a⟩

def roll (Ω : Weight) (i : ℤ) : Weight := Ω.slide (shift i)

/-- Permanent exponential in log radius. -/
def ofPerm (σ : ℝ) : Weight := ⟨fun _ => σ, 0⟩

structure Proper (Ω : Weight) : Prop where
  smooth : ContDiff ℝ ∞ Ω.slope
  bound (k : ℕ) : ∃ C, ∀ t, jnorm k Ω.slope t ≤ C
  nonneg (t) : 0 ≤ Ω.slope t

/-- Uniform control up to order `k`, without reference to the additive constant. -/
structure Control (Ω : Weight) (k : ℕ) (C : ℝ) : Prop where
  proper : Ω.Proper
  one_le : 1 ≤ C
  bound : ∀ t, jnorm k Ω.slope t ≤ C
  cnorm_val {x} : x ≠ 0 → cnorm k Ω.val x ≤ C * Ω x
  cnorm_inv {x} : x ≠ 0 → cnorm k Ω.val⁻¹ x ≤ C * (Ω x)⁻¹
  cd_omega : cdGauge k Ω.omega C

variable {Ω : Weight} {k n : ℕ}

theorem eval_of_ne (Ω : Weight) {x : V n} (hx : x ≠ 0) :
    Ω.eval x = Real.exp (Ω.log (Real.log (rad x))) := by
  rw [eval, ite_eq_right hx]

@[simp] theorem eval_zero (Ω : Weight) : Ω.eval (0 : V n) = 1 := by
  rw [eval, ite_eq_left rfl]

theorem eval_pos (Ω : Weight) (x : V n) : 0 < Ω.eval x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [eval_of_ne _ hx]; exact Real.exp_pos _

theorem val_of_ne (Ω : Weight) {x : V 4} (hx : x ≠ 0) :
    Ω x = Real.exp (Ω.log (Real.log (rad x))) := Ω.eval_of_ne hx

@[simp] theorem val_zero (Ω : Weight) : Ω 0 = 1 := Ω.eval_zero

theorem pos (Ω : Weight) (x) : 0 < Ω x := Ω.eval_pos x

@[simp] theorem omega_zero (Ω : Weight) : Ω.omega 0 = 0 := by simp [omega]

@[simp] theorem log_zero (Ω : Weight) : Ω.log 0 = Ω.offset := by simp [log]

namespace Proper

variable (h : Ω.Proper)
include h

theorem deriv (t : ℝ) : HasDerivAt Ω.log (Ω.slope t) t := by
  have hc := h.smooth.continuous
  unfold log
  exact (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt).const_add _

theorem smooth_log : ContDiff ℝ ∞ Ω.log := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (h.deriv t).differentiableAt, ?_⟩
  rw [show _root_.deriv Ω.log = _ from funext fun t => (h.deriv t).deriv]
  exact h.smooth

theorem smooth_eval {x : V n} (hx : x ≠ 0) : ContDiffAt ℝ ∞ Ω.eval x :=
  (h.smooth_log.contDiffAt.comp x ((contDiffAt_rad hx).log (rad_pos_iff.mpr hx).ne')).exp.congr_of_eventuallyEq
    ((eventually_ne_nhds hx).mono fun _ => Ω.eval_of_ne)

theorem smooth_val {x : V 4} (hx : x ≠ 0) : ContDiffAt ℝ ∞ Ω.val x := h.smooth_eval hx

theorem smooth_omega {x : V 4} (hx : x ≠ 0) : ContDiffAt ℝ ∞ Ω.omega x := by
  unfold omega
  exact (h.smooth.contDiffAt.comp x ((contDiffAt_rad hx).log (rad_pos_iff.mpr hx).ne')).smul
    (contDiffAt_dir hx)

theorem rpd_val (i : Fin 4) {x : V 4} (hx : x ≠ 0) :
    rpd i Ω.val x = Ω x * Ω.omega x i := by
  have hr := rad_pos_iff.mpr hx
  have hdr : DifferentiableAt ℝ rad x :=
    (contDiffAt_rad (k := 1) hx).differentiableAt one_ne_zero
  have hd := ((h.deriv _).comp_hasFDerivAt x
    ((Real.hasDerivAt_log hr.ne').comp_hasFDerivAt x hdr.hasFDerivAt)).exp
  have hd' := (hd.congr_of_eventuallyEq ((eventually_ne_nhds hx).mono fun _ => Ω.val_of_ne)).fderiv
  rw [rpd, pd, hd', val_of_ne Ω hx]
  simp only [Function.comp_apply, smul_apply, fderiv_rad hx,
    dotProduct_single, smul_eq_mul, omega, Pi.smul_apply, mul_one]
  field_simp

theorem monotone_log : Monotone Ω.log := monotone_of_hasDerivAt_nonneg h.deriv h.nonneg

theorem monotone_val {x y : V 4} (hx : x ≠ 0) (hxy : rad x ≤ rad y) : Ω x ≤ Ω y := by
  have hr := rad_pos_iff.mpr hx
  rw [val_of_ne _ hx, val_of_ne _ (rad_pos_iff.mp (hr.trans_le hxy))]
  exact Real.exp_le_exp.mpr (h.monotone_log (Real.log_le_log hr hxy))

theorem slide (a : ℝ) : (Ω.slide a).Proper where
  smooth := h.smooth.comp (contDiff_const.add contDiff_id)
  bound k :=
    let ⟨C,hC⟩ := h.bound k
    ⟨C, fun t => (jnorm_comp_add_left k Ω.slope a t).le.trans (hC _)⟩
  nonneg _ := h.nonneg _

theorem slide_log (a t : ℝ) : (Ω.slide a).log t = Ω.log (a + t) := by
  have hi := h.smooth.continuous.intervalIntegrable
    (μ := MeasureTheory.volume)
  simp only [Weight.slide, Weight.log]
  rw [intervalIntegral.integral_comp_add_left, add_zero, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem slide_eval (a : ℝ) (x : V n) :
    (Ω.slide a).eval x = Ω.eval (Real.exp a • x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [eval_of_ne _ hx, eval_of_ne _ (smul_ne_zero (Real.exp_pos _).ne' hx),
    h.slide_log, rad_smul, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (rad_pos_iff.mpr hx).ne', Real.log_exp]

theorem slide_val (a : ℝ) (x) : Ω.slide a x = Ω (Real.exp a • x) := h.slide_eval ..

theorem roll (i : ℤ) : (Ω.roll i).Proper := h.slide _

theorem roll_eval (i : ℤ) :
    (Ω.roll i).eval = recenter (n := n) i Ω.eval := by
  funext x
  rw [Weight.roll, h.slide_eval, exp_shift, recenter_apply, dy]

theorem roll_val (i : ℤ) : (Ω.roll i).val = recenter i Ω.val := h.roll_eval _

end Proper

theorem slide_omega (Ω : Weight) (a : ℝ) (x) :
    (Ω.slide a).omega x = Ω.omega (Real.exp a • x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [omega, omega, rad_smul, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (rad_pos_iff.mpr hx).ne', Real.log_exp,
    dir_smul (Real.exp_pos _)]
  rfl

theorem roll_omega (Ω : Weight) (i : ℤ) :
    (Ω.roll i).omega = recenter i Ω.omega := by
  funext x
  rw [roll, slide_omega, exp_shift, recenter_apply, dy]

/-! ### Permanent powers -/

theorem proper_ofPerm {σ : ℝ} (h : 0 ≤ σ) : (ofPerm σ).Proper where
  smooth := contDiff_const
  bound k := ⟨_, fun t => (jnorm_const k σ t).le⟩
  nonneg _ := h

theorem log_ofPerm (σ t : ℝ) : (ofPerm σ).log t = σ * t := by
  simp only [log, ofPerm, zero_add, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  exact mul_comm ..

theorem eval_ofPerm (σ : ℝ) (x : V n) :
    (ofPerm σ).eval x = Real.exp (σ * Real.log (rad x)) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [eval_of_ne _ hx, log_ofPerm]

theorem val_ofPerm (σ : ℝ) (x) :
    ofPerm σ x = Real.exp (σ * Real.log (rad x)) := eval_ofPerm ..

theorem val_ofPerm_smul (σ : ℝ) {a : ℝ} (ha : 0 < a) {x : V 4} (hx : x ≠ 0) :
    ofPerm σ (a • x) = Real.exp (σ * Real.log a) * ofPerm σ x := by
  rw [val_ofPerm, val_ofPerm, rad_smul, abs_of_pos ha,
    Real.log_mul ha.ne' (rad_pos_iff.mpr hx).ne', mul_add, Real.exp_add]

@[simp] theorem val_ofPerm_zero : (ofPerm 0).val = 1 := by
  funext x
  simp [val_ofPerm]

theorem omega_ofPerm (σ : ℝ) (x) : (ofPerm σ).omega x = σ • dir x := by
  rw [omega]; rfl

@[simp] theorem omega_ofPerm_zero : (ofPerm 0).omega = 0 := by
  funext x
  rw [omega_ofPerm, zero_smul, Pi.zero_apply]

/-! ### Estimates -/

namespace Control

variable {C : ℝ} (h : Ω.Control k C)
include h

theorem mono {D : ℝ} (hD : C ≤ D) : Ω.Control k D where
  proper := h.proper
  one_le := h.one_le.trans hD
  bound t := (h.bound t).trans hD
  cnorm_val hx :=
    (h.cnorm_val hx).trans (mul_le_mul_of_nonneg_right hD (Ω.pos _).le)
  cnorm_inv hx :=
    (h.cnorm_inv hx).trans (mul_le_mul_of_nonneg_right hD (inv_nonneg.mpr (Ω.pos _).le))
  cd_omega := CdBall.mono h.cd_omega hD

theorem lower {l : ℕ} (hl : l ≤ k) : Ω.Control l C where
  proper := h.proper
  one_le := h.one_le
  bound t := (jnorm_mono hl).trans (h.bound t)
  cnorm_val hx := (cnorm_mono hl).trans (h.cnorm_val hx)
  cnorm_inv hx := (cnorm_mono hl).trans (h.cnorm_inv hx)
  cd_omega := CdBall.lower h.cd_omega hl

theorem roll (i : ℤ) : (Ω.roll i).Control k C where
  proper := h.proper.roll _
  one_le := h.one_le
  bound t := (jnorm_comp_add_left k Ω.slope (shift i) t).le.trans (h.bound _)
  cnorm_val hx := by
    rw [h.proper.roll_val, cnorm_recenter, recenter_apply]
    exact h.cnorm_val (by simpa using hx)
  cnorm_inv hx := by
    rw [h.proper.roll_val, show (recenter i Ω.val)⁻¹ = recenter i Ω.val⁻¹ from rfl,
        cnorm_recenter, recenter_apply]
    exact h.cnorm_inv (by simpa using hx)
  cd_omega := by rw [roll_omega]; exact CdBall.recenter h.cd_omega _

theorem nonslip (t s : ℝ) : |Ω.log t - Ω.log s| ≤ C * |t-s| := by
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (h.proper.deriv x).differentiableAt)
    (fun x _ => by
      rw [(h.proper.deriv x).deriv]
      exact (norm_le_jnorm k _ _).trans (h.bound x)) convex_univ (mem_univ s) (mem_univ t)
  simpa only [Real.norm_eq_abs] using hh

/-- One-sided weight comparison. -/
theorem growth {x y : V 4} {D : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hD : 0 ≤ D)
    (hxy : Real.log (rad x) - Real.log (rad y) ≤ D) :
    Ω x / Ω y ≤ Real.exp (C * D) := by
  rw [val_of_ne _ hx, val_of_ne _ hy, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  let t := Real.log (rad x)
  let s := Real.log (rad y)
  have ht : t ≤ s + D := (sub_le_iff_le_add'.mp hxy)
  refine le_trans (sub_le_sub_right (h.proper.monotone_log ht) (Ω.log s)) ?_
  have := h.nonslip (s+D) s
  rw [add_sub_cancel_left, abs_of_nonneg hD] at this
  exact (le_abs_self _).trans this

end Control

private theorem nat_le_infty (k : ℕ) : (k:ℕ∞ω) ≤ ∞ :=
  (WithTop.coe_natCast (α := ℕ∞) k).ge.trans (WithTop.coe_le_coe.mpr le_top)

private theorem sphere_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : V 4 → E) (hf : ∀ x ≠ 0, ContDiffAt ℝ k f x) :
    ∃ C, 0 ≤ C ∧ ∀ x ≠ 0, jnorm k f (dir x) ≤ C := by
  have h : ContinuousOn (jnorm k f) {x | rad x = 1} :=
    fun _ hx => (hf _ (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))).continuousAt_jnorm.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_rad_eq 1).exists_bound_of_continuousOn h
  refine ⟨max C 0, le_max_right .., fun x hx => ?_⟩
  exact le_trans (le_abs_self _) ((hC _ (rad_dir hx)).trans (le_max_left ..))

private theorem centered_bound (h : Ω.Proper) (a : ℝ) :
    jnorm k (fun t => Ω.log (a + t) - Ω.log a) 0 ≤ jnorm k Ω.slope a := by
  cases k with
  | zero => simp [jnorm_zero]
  | succ k =>
    let f : ℝ → ℝ := fun t => Ω.log (a + t) - Ω.log a
    have hf (t) : HasDerivAt f (Ω.slope (a+t)) t := by
      simpa only [mul_one, Function.comp_def] using
        ((h.deriv _).comp t ((hasDerivAt_id' t).const_add a)).sub_const (Ω.log a)
    have hd : fderiv ℝ f = fun t => Ω.slope (a+t) • (1 : ℝ →L[ℝ] ℝ) := by
      funext t
      rw [(hf t).hasFDerivAt.fderiv]
      ext
      simp [mul_comm]
    change jnorm _ f _ ≤ _
    rw [jnorm_succ', hd]
    refine max_le ?_ ?_
    · have : f 0 = 0 := by simp [f]
      rw [this, norm_zero]
      exact jnorm_nonneg ..
    · have hs : ContDiffAt ℝ k (fun t => Ω.slope (a+t)) 0 :=
        ((h.smooth.of_le (nat_le_infty k)).comp (contDiff_const.add contDiff_id)).contDiffAt
      refine (jnorm_smul_const hs _).trans ?_
      rw [norm_one, one_mul, jnorm_comp_add_left, add_zero]
      exact jnorm_mono (Nat.le_succ _)

/-- Common estimate for introducing the radial coordinate on the unit sphere. -/
private theorem use_log (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (x : V 4), x ≠ 0 →
      ∀ f : ℝ → ℝ, ContDiff ℝ k f →
        jnorm k (f ∘ fun y => Real.log (rad y)) (dir x) ≤ C * jnorm k f 0 := by
  obtain ⟨B,hB,h⟩ := sphere_bound k (fun y => Real.log (rad y))
    (fun y hy => (contDiffAt_rad hy).log (rad_pos_iff.mpr hy).ne')
  refine ⟨k.factorial * (max 1 B)^k, by positivity, fun x hx f hf => ?_⟩
  have hd : dir x ≠ 0 := rad_pos_iff.mp (by rw [rad_dir hx]; exact zero_lt_one)
  have h0 : ContDiffAt ℝ k (fun y => Real.log (rad y)) (dir x) :=
    (contDiffAt_rad hd).log (rad_pos_iff.mpr hd).ne'
  refine (jnorm_comp hf.contDiffAt h0).trans ?_
  rw [rad_dir hx, Real.log_one, mul_right_comm]
  have := jnorm_nonneg k f 0
  gcongr
  exact h x hx

private theorem size_bound (k : ℕ) (S : ℝ) (F : ℝ → ℝ) (hd : ContDiff ℝ k F)
    (hpos : ∀ t, 0 < F t) (hm : ∀ s t, F (s+t) = F s * F t) :
    ∃ C, ∀ (Ω : Weight), Ω.Proper → (∀ t, jnorm k Ω.slope t ≤ S) →
      ∀ (G : V 4 → ℝ),
        (∀ y ≠ 0, G y = F (Ω.log (Real.log (rad y)))) →
        ∀ x ≠ 0, cnorm k G x ≤ C * G x := by
  obtain ⟨B,hB,h⟩ := use_log k
  let U := ((k.factorial:ℝ) * jnorm k F 0) * (max 1 S)^k
  refine ⟨B * U, fun Ω hp hs G hG x hx => ?_⟩
  let a := Real.log (rad x)
  let f (t : ℝ) := Ω.log (a+t) - Ω.log a
  have hf : ContDiff ℝ k f :=
    ((hp.smooth_log.of_le (nat_le_infty _)).comp
      (contDiff_const.add contDiff_id)).sub contDiff_const
  have hu : jnorm k (F ∘ f) 0 ≤ U := by
    refine (jnorm_comp hd.contDiffAt hf.contDiffAt).trans ?_
    rw [show f 0 = 0 by simp [f]]
    have := jnorm_nonneg k F 0
    unfold U
    gcongr
    exact (centered_bound hp a).trans (hs _)
  have hr := rad_pos_iff.mpr hx
  have hz : dir x ≠ 0 := rad_pos_iff.mp (by rw [rad_dir hx]; exact zero_lt_one)
  have he : (fun y => G (rad x • y)) =ᶠ[𝓝 (dir x)]
      G x • ((F ∘ f) ∘ fun y => Real.log (rad y)) := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    rw [hG _ (smul_ne_zero hr.ne' hy), hG _ hx, rad_smul, abs_of_pos hr,
      Real.log_mul hr.ne' (rad_pos_iff.mpr hy).ne', Pi.smul_apply, smul_eq_mul]
    change F (Ω.log (a + _)) = F (Ω.log a) * F (Ω.log (a + _) - Ω.log a)
    rw [← hm, add_sub_cancel]
  have hc : ContDiffAt ℝ k ((F ∘ f) ∘ fun y => Real.log (rad y)) (dir x) :=
    (hd.comp hf).contDiffAt.comp _ ((contDiffAt_rad hz).log (rad_pos_iff.mpr hz).ne')
  have hxp : 0 < G x := (hG x hx).symm ▸ hpos _
  rw [cnorm, jnorm_congr he, jnorm_const_smul _ hc, Real.norm_eq_abs, abs_of_pos hxp,
      mul_comm (B*U)]
  exact mul_le_mul_of_nonneg_left ((h x hx _ (hd.comp hf)).trans
    (mul_le_mul_of_nonneg_left hu hB)) hxp.le

private theorem omega_bound (k : ℕ) (S : ℝ) :
    ∃ C, ∀ (Ω : Weight), Ω.Proper → (∀ t, jnorm k Ω.slope t ≤ S) →
      cdGauge k Ω.omega C := by
  obtain ⟨B,hB,h⟩ := use_log k
  obtain ⟨D,hD,h'⟩ := sphere_bound k dir (fun _ => contDiffAt_dir)
  let U := B * max 0 S
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨2^k * U * D, fun Ω hp hs =>
    ⟨⟨Ω.omega_zero, fun hx => (hp.smooth_omega hx).of_le (nat_le_infty k)⟩,
     by positivity, fun {x} hx => ?_⟩⟩
  let a := Real.log (rad x)
  let f := fun t => Ω.slope (a+t)
  have hf := show ContDiff ℝ k f from
    (hp.smooth.of_le (nat_le_infty k)).comp (contDiff_const.add contDiff_id)
  have hj : jnorm k (f ∘ fun y => Real.log (rad y)) (dir x) ≤ U := by
    refine (h x hx _ hf).trans (mul_le_mul_of_nonneg_left ?_ hB)
    exact (jnorm_comp_add_left k Ω.slope _ _).le.trans ((hs _).trans (le_max_right ..))
  have hr := rad_pos_iff.mpr hx
  have hz : dir x ≠ 0 := rad_pos_iff.mp (by rw [rad_dir hx]; exact zero_lt_one)
  have he : (fun y => Ω.omega (rad x • y)) =ᶠ[𝓝 (dir x)]
      (f ∘ fun y : V 4 => Real.log (rad y)) • (dir : V 4 → V 4) := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    rw [omega, rad_smul, abs_of_pos hr, Real.log_mul hr.ne' (rad_pos_iff.mpr hy).ne',
      dir_smul hr]
    rfl
  have hc : ContDiffAt ℝ k (f ∘ fun y => Real.log (rad y)) (dir x) :=
    hf.contDiffAt.comp _ ((contDiffAt_rad hz).log (rad_pos_iff.mpr hz).ne')
  rw [cnorm, jnorm_congr he]
  refine (jnorm_smul hc (contDiffAt_dir hz)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hj (by positivity)) (h' x hx)
      (jnorm_nonneg ..) (by positivity))

/-- Slope estimates suffice for uniform control. -/
theorem control_family (k : ℕ) (S : ℝ) :
    ∃ C, ∀ (Ω : Weight), Ω.Proper → (∀ t, jnorm k Ω.slope t ≤ S) →
      Ω.Control k C := by
  obtain ⟨A,hA⟩ := size_bound k S Real.exp Real.contDiff_exp Real.exp_pos Real.exp_add
  obtain ⟨B,hB⟩ := size_bound k S (fun t => (Real.exp t)⁻¹)
    (Real.contDiff_exp.inv (fun _ => (Real.exp_pos _).ne'))
    (fun _ => inv_pos.mpr (Real.exp_pos _))
    (fun _ _ => by rw [Real.exp_add, mul_inv])
  obtain ⟨D,hD⟩ := omega_bound k S
  refine ⟨max (max 1 S) (max D (max A B)), fun Ω hp hs =>
    ⟨hp, (le_max_left ..).trans (le_max_left ..),
      fun t => (hs t).trans ((le_max_right ..).trans (le_max_left ..)),
      fun {x} hx => ?_, fun {x} hx => ?_,
      CdBall.mono (hD Ω hp hs) ((le_max_left ..).trans (le_max_right ..))⟩⟩
  · refine (hA Ω hp hs Ω.val (fun _ => Ω.val_of_ne) x hx).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))) (Ω.pos _).le
  · refine (hB Ω hp hs Ω.val⁻¹ (fun _ hx => congrArg Inv.inv (Ω.val_of_ne hx)) x hx).trans ?_
    rw [Pi.inv_apply]
    exact mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
      (inv_nonneg.mpr (Ω.pos _).le)

theorem Proper.control (h : Ω.Proper) (k : ℕ) : ∃ C, Ω.Control k C := by
  obtain ⟨S,hS⟩ := h.bound k
  obtain ⟨C,hC⟩ := control_family k S
  exact ⟨C,hC Ω h hS⟩

theorem Proper.cd_omega (h : Ω.Proper) (k : ℕ) : (cdGauge k).mem Ω.omega :=
  let ⟨C,hC⟩ := h.control k
  ⟨C,hC.cd_omega⟩

end Weight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone

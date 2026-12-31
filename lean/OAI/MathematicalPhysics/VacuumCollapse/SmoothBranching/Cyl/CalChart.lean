module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Chamber charts on the Cartesian cylinder

See manuscript Za3.1. There are three charts with full Euclidean coordinate
ranges:
* I: time τ (increasing towards shrinkage) and spatial x; covers X less
  the positive time axis.
* E (annular coordinates): same domain and same spatial x, with time t s.t.
  t + τ = r (clipped near the negative axis; see `World.Switch`).
* D (full expanding chamber disk): covers X less the negative time axis.
  Spatial w; time t agrees with E away from the clipping region.

Here r is the true radial clock,
`100 * log (8 * rad x) = -(100/99) * log (8 * rad w)`; and w = exp(-r) • x.
If p denotes physical coordinates in X, write q for p 0 and y for sp p. Then
y = exp(-τ) • x = exp(t) • w and the time q transitions smoothly between
-exp(-τ) and exp(t) as r increases through [-1/2,1/2].

The 'charts' are maps `ofI`, etc., from coordinates to the cylinder,
diffeomorphic onto their stated images (`domI`, etc.). `toI`, etc., give the
inverse maps on these images; values outside immaterial.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions

open Real _root_.Filter _root_.Set World
open scoped Topology _root_.ContDiff

/-- True (unclipped) radial clock in I and E. Only used off-axis. -/
def rI (x : V 3) : ℝ := 100 * log (8 * rad x)

/-- True (unclipped) radial clock in D. Only used off-axis. -/
def rD (w : V 3) : ℝ := - rI w / 99

def toDisk (x : V 3) : V 3 := exp (-rI x) • x

def ofDisk (w : V 3) : V 3 := exp (rD w) • w

def blend (r : ℝ) : ℝ := smoothTransition (r + 1 / 2)

def qI (r : ℝ) : ℝ := blend r * exp r - (1 - blend r)

def qD (r : ℝ) : ℝ := blend r - (1 - blend r) * exp (-r)

def ofI (u : V 4) : V 4 :=
  exp (-(u 0)) • tx (qI (radClock (sp u))) (sp u)

def ofE (u : V 4) : V 4 := ofI (switch u)

def ofD (u : V 4) : V 4 :=
  exp (u 0) • tx (qD (-radClock (sp u) / 99)) (sp u)

def toI : V 4 → V 4 := Function.invFun ofI

def toE (p : V 4) : V 4 := switch (toI p)

def toD : V 4 → V 4 := Function.invFun ofD

def domI : Set (V 4) := {p | sp p ≠ 0 ∨ p 0 < 0}

def domD : Set (V 4) := {p | sp p ≠ 0 ∨ 0 < p 0}

/-! ## Spatial change of chart -/

variable {x w : V 3} {r : ℝ}

theorem radClock_eq (hx : 1 / 32 ≤ rad x) : radClock x = rI x :=
  radClock_eq_log hx

theorem radiusAt_rI (hx : x ≠ 0) : radiusAt (rI x) = rad x := by
  unfold rI radiusAt rim
  rw [mul_div_cancel_left₀ _ (by norm_num), exp_log (mul_pos (by norm_num) (rad_pos_iff.mpr hx))]
  ring

theorem rI_le_iff (hx : x ≠ 0) : rI x ≤ r ↔ rad x ≤ radiusAt r := by
  rw [← radiusAt_strictMono.le_iff_le, radiusAt_rI hx]

theorem le_rI_iff (hx : x ≠ 0) : r ≤ rI x ↔ radiusAt r ≤ rad x := by
  rw [← radiusAt_strictMono.le_iff_le, radiusAt_rI hx]

theorem rD_le_iff (hw : w ≠ 0) : rD w ≤ r ↔ radiusAt (-99 * r) ≤ rad w := by
  rw [← le_rI_iff hw, rD]
  constructor <;> intro <;> linarith

theorem le_rD_iff (hw : w ≠ 0) : r ≤ rD w ↔ rad w ≤ radiusAt (-99 * r) := by
  rw [← rI_le_iff hw, rD]
  constructor <;> intro <;> linarith

theorem rI_exp_smul (hx : x ≠ 0) (a : ℝ) :
    rI (exp a • x) = 100 * a + rI x := by
  rw [rI, rad_smul, abs_of_pos (exp_pos _), mul_left_comm,
    log_mul (exp_pos _).ne' (mul_ne_zero (by norm_num) (rad_eq_zero.not.mpr hx)),
    log_exp, mul_add]
  rfl

@[simp] theorem toDisk_eq_zero : toDisk x = 0 ↔ x = 0 := by simp [toDisk]

@[simp] theorem ofDisk_eq_zero : ofDisk w = 0 ↔ w = 0 := by simp [ofDisk]

theorem rD_toDisk (hx : x ≠ 0) : rD (toDisk x) = rI x := by
  rw [rD, toDisk, rI_exp_smul hx]
  ring

theorem rI_ofDisk (hw : w ≠ 0) : rI (ofDisk w) = rD w := by
  rw [ofDisk, rI_exp_smul hw, rD]
  ring

@[simp] theorem ofDisk_toDisk (x : V 3) : ofDisk (toDisk x) = x := by
  by_cases hx : x = 0
  · simpa only [hx] using (ofDisk_eq_zero.mpr (toDisk_eq_zero.mpr rfl))
  rw [ofDisk, rD_toDisk hx, toDisk, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]

@[simp] theorem toDisk_ofDisk (w : V 3) : toDisk (ofDisk w) = w := by
  by_cases hw : w = 0
  · simpa only [hw] using (toDisk_eq_zero.mpr (ofDisk_eq_zero.mpr rfl))
  rw [toDisk, rI_ofDisk hw, ofDisk, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]

theorem contDiffAt_rI (hx : x ≠ 0) : ContDiffAt ℝ ∞ rI x :=
  contDiffAt_const.mul ((contDiffAt_const.mul (contDiffAt_rad hx)).log
    (mul_ne_zero (by norm_num) (rad_eq_zero.not.mpr hx)))

theorem contDiffAt_rD (hw : w ≠ 0) : ContDiffAt ℝ ∞ rD w :=
  (contDiffAt_rI hw).neg.div_const 99

theorem contDiffAt_toDisk (hx : x ≠ 0) : ContDiffAt ℝ ∞ toDisk x :=
  (contDiffAt_rI hx).neg.exp.smul contDiffAt_id

theorem contDiffAt_ofDisk (hw : w ≠ 0) : ContDiffAt ℝ ∞ ofDisk w :=
  (contDiffAt_rD hw).exp.smul contDiffAt_id

/-! ## Transition -/

theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

theorem monotone_blend : Monotone blend :=
  fun _ _ h => smoothTransition.monotone (by linarith)

theorem blend_nonneg (r : ℝ) : 0 ≤ blend r := smoothTransition.nonneg _
theorem blend_le_one (r : ℝ) : blend r ≤ 1 := smoothTransition.le_one _

theorem blend_left (hr : r ≤ -1 / 2) : blend r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem blend_right (hr : 1 / 2 ≤ r) : blend r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem blend_zero : blend 0 = 1 / 2 := by
  rw [blend, zero_add, smoothTransition, div_eq_div_iff
    (smoothTransition.pos_denom _).ne' (by norm_num : (2 : ℝ) ≠ 0)]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  ring

theorem contDiff_qI : ContDiff ℝ ∞ qI :=
  (contDiff_blend.mul contDiff_exp).sub (contDiff_const.sub contDiff_blend)

theorem contDiff_qD : ContDiff ℝ ∞ qD :=
  contDiff_blend.sub ((contDiff_const.sub contDiff_blend).mul contDiff_id.neg.exp)

theorem qI_left (hr : r ≤ -1 / 2) : qI r = -1 := by simp [qI, blend_left hr]

theorem qD_right (hr : 1 / 2 ≤ r) : qD r = 1 := by simp [qD, blend_right hr]

theorem qI_eq (r : ℝ) : qI r = exp r * qD r := by
  rw [qI, qD, mul_sub, mul_left_comm _ (1 - _), ← exp_add, add_neg_cancel, exp_zero, mul_one,
    mul_comm]

private theorem qI_clock (hx : x ≠ 0) : qI (radClock x) = qI (rI x) := by
  by_cases h : 1 / 32 ≤ rad x
  · rw [radClock_eq h]
  have hr : rad x ≤ radiusAt (-1 / 2) :=
    (le_of_not_ge h).trans (radiusAt_large (by norm_num))
  rw [qI_left ((radClock_le_iff (by norm_num)).mpr hr), qI_left ((rI_le_iff hx).mpr hr)]

private theorem qD_clock (hw : w ≠ 0) : qD (-radClock w / 99) = qD (rD w) := by
  by_cases h : 1 / 32 ≤ rad w
  · rw [radClock_eq h, rD]
  have hr : rad w ≤ radiusAt (-99 * (1 / 2)) :=
    (le_of_not_ge h).trans (radiusAt_large (by norm_num))
  have h' := (radClock_le_iff (by norm_num : (-75 : ℝ) ≤ -99 * (1 / 2))).mpr hr
  rw [qD_right (by linarith), qD_right ((le_rD_iff hw).mpr hr)]

theorem contDiff_ofI : ContDiff ℝ ∞ ofI :=
  (contDiff_apply ℝ ℝ 0).neg.exp.smul
    ((contDiff_qI.comp (contDiff_radClock.comp contDiff_sp)).tx contDiff_sp)

theorem contDiff_ofE : ContDiff ℝ ∞ ofE :=
  contDiff_ofI.comp contDiff_switch

theorem contDiff_ofD : ContDiff ℝ ∞ ofD :=
  (contDiff_apply ℝ ℝ 0).exp.smul ((contDiff_qD.comp
    ((contDiff_radClock.comp contDiff_sp).neg.div_const 99)).tx contDiff_sp)

theorem ofI_tx (τ : ℝ) (hx : x ≠ 0) :
    ofI (tx τ x) = exp (-τ) • tx (qI (rI x)) x := by
  rw [ofI, tx_zero, sp_tx, qI_clock hx]

theorem ofD_tx (t : ℝ) (hw : w ≠ 0) :
    ofD (tx t w) = exp t • tx (qD (rD w)) w := by
  rw [ofD, tx_zero, sp_tx, qD_clock hw]

theorem ofI_left {u : V 4} (h : rad (sp u) ≤ radiusAt (-1 / 2)) :
    ofI u = exp (-(u 0)) • tx (-1) (sp u) := by
  rw [ofI, qI_left ((radClock_le_iff (by norm_num)).mpr h)]

theorem ofD_right {u : V 4} (h : rad (sp u) ≤ radiusAt (-99 * (1 / 2))) :
    ofD u = exp (u 0) • tx 1 (sp u) := by
  have h' := (radClock_le_iff (by norm_num : (-75 : ℝ) ≤ -99 * (1 / 2))).mpr h
  rw [ofD, qD_right (by linarith)]

theorem ofI_eq_ofD (τ : ℝ) (hx : x ≠ 0) :
    ofI (tx τ x) = ofD (tx (rI x - τ) (toDisk x)) := by
  rw [ofI_tx τ hx, ofD_tx _ (toDisk_eq_zero.not.mpr hx), rD_toDisk hx, toDisk,
    ← tx_smul, ← tx_smul, qI_eq, ← mul_assoc, smul_smul, ← exp_add, ← exp_add,
    show -τ + rI x = rI x - τ by ring, show rI x - τ + -rI x = -τ by ring]

theorem ofD_eq_ofI (t : ℝ) (hw : w ≠ 0) :
    ofD (tx t w) = ofI (tx (rD w - t) (ofDisk w)) := by
  rw [ofI_eq_ofD _ (ofDisk_eq_zero.not.mpr hw), rI_ofDisk hw, toDisk_ofDisk, sub_sub_cancel]

theorem ofE_tx (t : ℝ) (hx : 1 / 32 ≤ rad x) : ofE (tx t x) = ofD (tx t (toDisk x)) := by
  rw [ofE, switch_tx, radClock_eq hx, ofI_eq_ofD _ (rad_pos_iff.mp (by linarith)),
    sub_sub_cancel]

@[simp] theorem sp_ofI (u : V 4) : sp (ofI u) = exp (-(u 0)) • sp u := by
  rw [ofI, sp_smul, sp_tx]

@[simp] theorem sp_ofD (u : V 4) : sp (ofD u) = exp (u 0) • sp u := by
  rw [ofD, sp_smul, sp_tx]

/-! ## Invertibility

Off-axis, the radial clock is determined by q/|y|. -/

private def slope (r : ℝ) : ℝ :=
  8 * (blend r * exp (99 * r / 100) - (1 - blend r) * exp (-r / 100))

private theorem qI_div (r : ℝ) : qI r / radiusAt r = slope r := by
  rw [qI, slope, div_eq_iff (radiusAt_pos r).ne', radiusAt, rim]
  have e : exp r = exp (99 * r / 100) * exp (r / 100) := by
    rw [← exp_add]
    congr 1
    ring
  have d : exp (-r / 100) * exp (r / 100) = 1 := by
    rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
  rw [e]
  linear_combination (1 - blend r) * d

private theorem cd_slope : ContDiff ℝ ∞ slope :=
  contDiff_const.mul ((contDiff_blend.mul
    ((contDiff_const.mul contDiff_id).div_const 100).exp).sub
    ((contDiff_const.sub contDiff_blend).mul (contDiff_id.neg.div_const 100).exp))

private theorem dslope_pos (r : ℝ) : 0 < deriv slope r := by
  have b' := (contDiff_blend.differentiable (by simp) r).hasDerivAt
  have f' := (((hasDerivAt_id' r).const_mul 99).div_const 100).exp
  have g' := ((hasDerivAt_id' r).neg.div_const 100).exp
  have h : HasDerivAt slope _ r :=
    ((b'.mul f').sub ((b'.const_sub 1).mul g')).const_mul 8
  rw [h.deriv]
  apply mul_pos (by norm_num)
  rw [sub_eq_add_neg, neg_add, neg_mul, neg_neg,
    ← mul_neg, ← mul_neg, ← neg_div, neg_neg]
  have hn : 0 ≤ deriv blend r := monotone_blend.deriv_nonneg
  have hb := blend_nonneg r
  have hb' := sub_nonneg.mpr (blend_le_one r)
  rcases eq_or_lt_of_le hb with e | e
  · rw [← e]
    positivity
  · positivity

private theorem slope_strictMono : StrictMono slope := strictMono_of_deriv_pos dslope_pos

private theorem slope_surj : Function.Surjective slope := by
  intro s
  let k := 100 * (|s|+1)
  have hk : 1 / 2 ≤ k := by unfold k; linarith [abs_nonneg s]
  apply intermediate_value_univ (-k) k cd_slope.continuous
  constructor
  · rw [slope, blend_left (by linarith), zero_mul, sub_zero, neg_neg]
    linarith [add_one_le_exp (k / 100), neg_le_abs s]
  · rw [slope, blend_right hk, sub_self, zero_mul]
    linarith [add_one_le_exp (99 * k / 100), le_abs_self s]

private def slopeEquiv : ℝ ≃ₜ ℝ :=
  (slope_strictMono.orderIsoOfSurjective _ slope_surj).toHomeomorph

private def invTime (p : V 4) : ℝ :=
  (slopeEquiv.symm (p 0 / rad (sp p)) - rI (sp p)) / 100

variable {p u : V 4}

private theorem cd_invTime (hp : sp p ≠ 0) : ContDiffAt ℝ ∞ invTime p := by
  have hi : ContDiff ℝ ∞ slopeEquiv.symm := slopeEquiv.contDiff_symm_deriv
    (fun r => (dslope_pos r).ne') (fun r => (cd_slope.differentiable (by simp) r).hasDerivAt)
    cd_slope
  have hs := (contDiff_sp (m := ∞) (n := 3)).contDiffAt (x := p)
  exact ((hi.contDiffAt.comp p ((contDiff_apply ℝ ℝ 0).contDiffAt.div
    ((contDiffAt_rad hp).comp p hs) (rad_eq_zero.not.mpr hp))).sub
    ((contDiffAt_rI hp).comp p hs)).div_const 100

private theorem slope_ofI (τ : ℝ) (hx : x ≠ 0) :
    ofI (tx τ x) 0 / rad (sp (ofI (tx τ x))) = slope (rI x) := by
  rw [ofI_tx τ hx, sp_smul, sp_tx, Pi.smul_apply, tx_zero, smul_eq_mul, rad_smul,
    abs_of_pos (exp_pos _), mul_div_mul_left _ _ (exp_pos _).ne', ← qI_div, radiusAt_rI hx]

private theorem time_ofI (τ : ℝ) (hx : x ≠ 0) : invTime (ofI (tx τ x)) = τ := by
  rw [invTime, slope_ofI τ hx, show slope (rI x) = slopeEquiv (rI x) from rfl,
    slopeEquiv.symm_apply_apply, sp_ofI, tx_zero, sp_tx, rI_exp_smul hx]
  ring

private theorem offAxis (hp : sp p ≠ 0) :
    ofI (tx (invTime p) (exp (invTime p) • sp p)) = p := by
  let x := exp (invTime p) • sp p
  have hx : x ≠ 0 := smul_ne_zero (exp_pos _).ne' hp
  have hr : rI x = slopeEquiv.symm (p 0 / rad (sp p)) := by
    unfold x
    rw [rI_exp_smul hp, invTime]
    ring
  have hs : sp (ofI (tx (invTime p) x)) = sp p := by
    rw [sp_ofI, tx_zero, sp_tx]
    unfold x
    rw [smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
  have hq := slope_ofI (invTime p) hx
  rw [hs, show slope _ = slopeEquiv _ from rfl, hr, slopeEquiv.apply_symm_apply] at hq
  have he := (div_left_inj' (rad_eq_zero.not.mpr hp)).mp hq
  change ofI (tx (invTime p) x) = p
  exact (tx_sp _).symm.trans ((congrArg₂ tx he hs).trans (tx_sp p))

@[simp] theorem ofI_axis (τ : ℝ) : ofI (tx τ 0) = tx (-exp (-τ)) 0 := by
  rw [ofI_left, ← tx_smul, tx_zero, sp_tx, smul_zero, mul_neg_one]
  rw [sp_tx, rad_zero]; exact (radiusAt_pos _).le

@[simp] theorem ofD_axis (t : ℝ) : ofD (tx t 0) = tx (exp t) 0 := by
  rw [ofD_right, ← tx_smul, tx_zero, sp_tx, smul_zero, mul_one]
  rw [sp_tx, rad_zero]; exact (radiusAt_pos _).le

private theorem split (p : V 4) : ∃ t x, tx t x = p := ⟨_, _, tx_sp p⟩

theorem injective_ofI : Function.Injective ofI := by
  intro u v h
  obtain ⟨τ, x, rfl⟩ := split u
  obtain ⟨s, z, rfl⟩ := split v
  have hxz : x = 0 ↔ z = 0 := by
    simpa using show sp (ofI (tx τ x)) = 0 ↔ sp (ofI (tx s z)) = 0 by rw [h]
  by_cases hx : x = 0
  · have hz := hxz.mp hx
    subst x z
    rw [ofI_axis, ofI_axis] at h
    have ht := congrArg (fun p : V 4 => p 0) h
    simp only [tx_zero, neg_inj, exp_eq_exp] at ht
    rw [ht]
  · have ht : τ = s := by
      calc
        _ = _ := (time_ofI τ hx).symm
        _ = s := by rw [h, time_ofI s (hxz.not.mp hx)]
    subst s
    have he := congrArg sp h
    rw [sp_ofI, sp_ofI, tx_zero, tx_zero, sp_tx, sp_tx] at he
    rw [smul_right_injective _ (exp_pos _).ne' he]

theorem injective_ofD : Function.Injective ofD := by
  intro u v h
  obtain ⟨t, w, rfl⟩ := split u
  obtain ⟨s, z, rfl⟩ := split v
  have hwz : w = 0 ↔ z = 0 := by
    simpa using show sp (ofD (tx t w)) = 0 ↔ sp (ofD (tx s z)) = 0 by rw [h]
  by_cases hw : w = 0
  · have hz := hwz.mp hw
    subst w z
    rw [ofD_axis, ofD_axis] at h
    have ht := congrArg (fun p : V 4 => p 0) h
    simp only [tx_zero, exp_eq_exp] at ht
    rw [ht]
  · rw [ofD_eq_ofI t hw, ofD_eq_ofI s (hwz.not.mp hw)] at h
    have he := injective_ofI h
    have hh := congrArg sp he
    rw [sp_tx, sp_tx] at hh
    have hz : w = z := by simpa using congrArg toDisk hh
    subst z
    have ht := congrArg (fun p : V 4 => p 0) he
    simp only [tx_zero, sub_right_inj] at ht
    rw [ht]

@[simp] theorem toI_ofI (u : V 4) : toI (ofI u) = u :=
  Function.leftInverse_invFun injective_ofI u

@[simp] theorem toE_ofE (u : V 4) : toE (ofE u) = u := by
  rw [toE, ofE, toI_ofI, switch_switch]

@[simp] theorem toD_ofD (u : V 4) : toD (ofD u) = u :=
  Function.leftInverse_invFun injective_ofD u

private theorem offAxisI (hp : sp p ≠ 0) : ofI (toI p) = p := by
  rw [← offAxis hp, toI_ofI]

private theorem offAxisD (hp : sp p ≠ 0) : ofD (toD p) = p := by
  have hx : exp (invTime p) • sp p ≠ 0 := smul_ne_zero (exp_pos _).ne' hp
  rw [← offAxis hp, ofI_eq_ofD _ hx, toD_ofD]

private theorem axisI (hp : sp p = 0) (hq : 0 < -(p 0)) :
    ∃ f, ContDiffAt ℝ ∞ f p ∧ ∀ᶠ p' in 𝓝 p, ofI (f p') = p' := by
  let f := fun p' : V 4 => tx (-log (-(p' 0))) ((-(p' 0))⁻¹ • sp p')
  have hq' : ContDiffAt ℝ ∞ (fun p' : V 4 => -(p' 0)) p :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.neg
  have hf : ContDiffAt ℝ ∞ f p :=
    (hq'.log hq.ne').neg.tx ((hq'.inv hq.ne').smul contDiff_sp.contDiffAt)
  have hs : rad (sp (f p)) < radiusAt (-1 / 2) := by
    simpa only [f, sp_tx, hp, smul_zero, rad_zero] using radiusAt_pos (-1 / 2)
  have hc : ContinuousAt (fun p' => rad (sp (f p'))) p :=
    continuous_rad.continuousAt.comp hf.sp.continuousAt
  refine ⟨f, hf, ?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds hs), hq'.continuousAt.eventually (lt_mem_nhds hq)]
    with p' hs' h'
  change 0 < -(p' 0) at h'
  rw [ofI_left hs'.le, ← tx_smul]
  simp only [f, sp_tx, tx_zero, neg_neg, exp_log h', mul_neg_one,
    smul_smul, mul_inv_cancel₀ h'.ne', one_smul, tx_sp]

private theorem axisD (hp : sp p = 0) (hq : 0 < (p 0)) :
    ∃ f, ContDiffAt ℝ ∞ f p ∧ ∀ᶠ p' in 𝓝 p, ofD (f p') = p' := by
  let f := fun p' : V 4 => tx (log ((p' 0))) (((p' 0))⁻¹ • sp p')
  have hq' : ContDiffAt ℝ ∞ (fun p' : V 4 => (p' 0)) p :=
    (contDiff_apply ℝ ℝ 0).contDiffAt
  have hf : ContDiffAt ℝ ∞ f p :=
    (hq'.log hq.ne').tx ((hq'.inv hq.ne').smul contDiff_sp.contDiffAt)
  have hs : rad (sp (f p)) < radiusAt (-99 * (1 / 2)) := by
    simpa only [f, sp_tx, hp, smul_zero, rad_zero] using radiusAt_pos (-99 * (1 / 2))
  have hc : ContinuousAt (fun p' => rad (sp (f p'))) p :=
    continuous_rad.continuousAt.comp hf.sp.continuousAt
  refine ⟨f, hf, ?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds hs), hq'.continuousAt.eventually (lt_mem_nhds hq)]
    with p' hs' h'
  change 0 < (p' 0) at h'
  rw [ofD_right hs'.le, ← tx_smul]
  simp only [f, sp_tx, tx_zero, exp_log h', mul_one,
    smul_smul, mul_inv_cancel₀ h'.ne', one_smul, tx_sp]

theorem ofI_toI (hp : p ∈ domI) : ofI (toI p) = p := by
  by_cases h : sp p = 0
  · obtain ⟨f, _, hf⟩ := axisI h (neg_pos.mpr (hp.resolve_left (not_not.mpr h)))
    rw [← hf.self_of_nhds, toI_ofI]
  · exact offAxisI h

theorem ofI_mem (u : V 4) : ofI u ∈ domI := by
  obtain ⟨t, x, rfl⟩ := split u
  by_cases hx : x = 0
  · right
    simpa only [hx, ofI_axis, tx_zero, neg_neg_iff_pos] using exp_pos (-t)
  · left
    simp [hx]

theorem isOpen_domI : IsOpen domI :=
  (isClosed_eq continuous_sp continuous_const).isOpen_compl.union
    (isOpen_lt (continuous_apply _) continuous_const)

theorem contDiffAt_toI (hp : p ∈ domI) : ContDiffAt ℝ ∞ toI p := by
  by_cases h : sp p = 0
  · obtain ⟨f, hcf, hf⟩ := axisI h (neg_pos.mpr (hp.resolve_left (not_not.mpr h)))
    refine hcf.congr_of_eventuallyEq ?_
    filter_upwards [hf] with p' h'
    exact (congrArg toI h').symm.trans (toI_ofI _)
  · let z := fun p' : V 4 => exp (invTime p') • sp p'
    have ht := cd_invTime h
    have hz : ContDiffAt ℝ ∞ z p := ht.exp.smul contDiff_sp.contDiffAt
    refine (ht.tx hz).congr_of_eventuallyEq ?_
    filter_upwards [continuous_sp.continuousAt.eventually_ne h] with p' h'
    exact (congrArg toI (offAxis h')).symm.trans (toI_ofI _)

theorem ofD_toD (hp : p ∈ domD) : ofD (toD p) = p := by
  by_cases h : sp p = 0
  · obtain ⟨f, _, hf⟩ := axisD h (hp.resolve_left (not_not.mpr h))
    rw [← hf.self_of_nhds, toD_ofD]
  · exact offAxisD h

theorem ofD_mem (u : V 4) : ofD u ∈ domD := by
  obtain ⟨t, x, rfl⟩ := split u
  by_cases hx : x = 0
  · right
    simpa only [hx, ofD_axis, tx_zero] using exp_pos (t)
  · left
    simp [hx]

theorem isOpen_domD : IsOpen domD :=
  (isClosed_eq continuous_sp continuous_const).isOpen_compl.union
    (isOpen_lt continuous_const (continuous_apply _))

theorem contDiffAt_toD (hp : p ∈ domD) : ContDiffAt ℝ ∞ toD p := by
  by_cases h : sp p = 0
  · obtain ⟨f, hcf, hf⟩ := axisD h (hp.resolve_left (not_not.mpr h))
    refine hcf.congr_of_eventuallyEq ?_
    filter_upwards [hf] with p' h'
    exact (congrArg toD h').symm.trans (toD_ofD _)
  · let z := fun p' : V 4 => exp (invTime p') • sp p'
    have ht := cd_invTime h
    have hz : ContDiffAt ℝ ∞ z p := ht.exp.smul contDiff_sp.contDiffAt
    have hz0 : z p ≠ 0 := smul_ne_zero (exp_pos _).ne' h
    refine ((((contDiffAt_rI hz0).comp p hz).sub ht).tx
      ((contDiffAt_toDisk hz0).comp p hz)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_sp.continuousAt.eventually_ne h] with p' h'
    have he := offAxis h'
    have hz0' : z p' ≠ 0 := smul_ne_zero (exp_pos _).ne' h'
    rw [ofI_eq_ofD _ hz0'] at he
    exact (congrArg toD he).symm.trans (toD_ofD _)

theorem ofE_toE (hp : p ∈ domI) : ofE (toE p) = p := by
  rw [ofE, toE, switch_switch, ofI_toI hp]

theorem ofE_mem (u : V 4) : ofE u ∈ domI := ofI_mem _

theorem contDiffAt_toE (hp : p ∈ domI) : ContDiffAt ℝ ∞ toE p :=
  contDiff_switch.contDiffAt.comp p (contDiffAt_toI hp)

theorem domI_subset_X : domI ⊆ X := by
  rintro _ h rfl
  simp [domI] at h

theorem domD_subset_X : domD ⊆ X := by
  rintro _ h rfl
  simp [domD] at h

theorem dom_cover (hp : p ∈ X) : p ∈ domI ∨ p ∈ domD := by
  by_cases h : sp p = 0
  · have hn : p 0 ≠ 0 := by
      intro e
      apply mem_X.mp hp
      rw [← tx_sp p, h, e, tx_zero_zero]
    rcases hn.lt_or_gt with h'|h'
    · exact .inl (.inr h')
    · exact .inr (.inr h')
  · exact .inl (.inl h)

theorem ofI_ne (u : V 4) : ofI u ≠ 0 := domI_subset_X (ofI_mem u)
theorem ofE_ne (u : V 4) : ofE u ≠ 0 := domI_subset_X (ofE_mem u)
theorem ofD_ne (u : V 4) : ofD u ≠ 0 := domD_subset_X (ofD_mem u)

/-! ## Dilations -/

theorem ofI_shift (τ a : ℝ) (x : V 3) :
    ofI (tx (τ - a) x) = exp a • ofI (tx τ x) := by
  simp only [ofI, tx_zero, sp_tx, smul_smul, ← exp_add, neg_sub, ← sub_eq_add_neg]

theorem ofE_shift (t a : ℝ) (x : V 3) :
    ofE (tx (t + a) x) = exp a • ofE (tx t x) := by
  rw [ofE, ofE, switch_tx, switch_tx, ← sub_sub, ofI_shift]

theorem ofD_shift (t a : ℝ) (w : V 3) :
    ofD (tx (t + a) w) = exp a • ofD (tx t w) := by
  rw [add_comm]
  simp only [ofD, tx_zero, sp_tx, smul_smul, ← exp_add]

theorem toI_exp_smul (hp : p ∈ domI) (a : ℝ) :
    toI (exp a • p) = tx (toI p 0 - a) (sp (toI p)) := by
  have h := ofI_shift (toI p 0) a (sp (toI p))
  rw [tx_sp, ofI_toI hp] at h
  rw [← h, toI_ofI]

theorem toE_exp_smul (hp : p ∈ domI) (a : ℝ) :
    toE (exp a • p) = tx (toE p 0 + a) (sp (toE p)) := by
  have h := ofE_shift (toE p 0) a (sp (toE p))
  rw [tx_sp, ofE_toE hp] at h
  rw [← h, toE_ofE]

theorem toD_exp_smul (hp : p ∈ domD) (a : ℝ) :
    toD (exp a • p) = tx (toD p 0 + a) (sp (toD p)) := by
  have h := ofD_shift (toD p 0) a (sp (toD p))
  rw [tx_sp, ofD_toD hp] at h
  rw [← h, toD_ofD]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

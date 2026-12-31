module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Chamber radial clock and switch

In the overlap we use two temporal coordinates `τ` and `t`, related by
`radClock x = τ + t` where `radClock` is a shifted log-radius. We use
`switch` even outside the overlap, e.g. to describe cuts. It is convenient
to use a global smooth map, so we flatten the radial clock toward radius
zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

noncomputable section
open scoped ContDiff
open Real

/-- Smooth clip near zero. -/
private def clip (r : ℝ) : ℝ :=
  1 / 8 + smoothTransition (8 * r - 1) * (r - 1 / 8)

private theorem clip_lo {r : ℝ} (h : r ≤ 1 / 8) : clip r = 1 / 8 := by
  unfold clip
  rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

private theorem clip_hi {r : ℝ} (h : 1 / 4 ≤ r) : clip r = r := by
  unfold clip
  rw [smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem clip_lt {r : ℝ} (h : r < 1 / 4) : clip r < 1 / 4 := by
  rcases le_total r (1 / 8) with hr | hr
  · rw [clip_lo hr]; norm_num
  unfold clip
  linarith [mul_le_of_le_one_left (sub_nonneg.mpr hr) (smoothTransition.le_one (8 * r - 1))]

private theorem clip_pos (r : ℝ) : 0 < clip r := by
  rcases le_total r (1 / 8) with hr | hr
  · rw [clip_lo hr]; norm_num
  exact add_pos_of_pos_of_nonneg (by norm_num) <|
    mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr hr)

private theorem clip_cd : ContDiff ℝ ∞ clip := by
  unfold clip
  exact contDiff_const.add ((smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_id.sub contDiff_const))

/-- Logarithmic radial clock near and beyond the rim. -/
public def radClock (x : V 3) : ℝ := 100 * log (clip (8 * rad x))

public theorem contDiff_radClock : ContDiff ℝ ∞ radClock := by
  suffices h : ContDiff ℝ ∞ (fun x : V 3 => clip (8 * rad x)) from
    contDiff_const.mul (h.log fun _ => (clip_pos _).ne')
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c := (1 / 8 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_rad.continuousAt (gt_mem_nhds
      (show rad (0 : V 3) < 1 / 64 by rw [rad_zero]; norm_num))] with y hy
    exact clip_lo (by change rad y < 1 / 64 at hy; linarith)
  · exact clip_cd.contDiffAt.comp x <| contDiffAt_const.mul (contDiffAt_rad hx)

public theorem continuous_radClock : Continuous radClock :=
  contDiff_radClock.continuous

/-- Radius corresponding to a clock level (on logarithmic range). -/
@[expose] public def radiusAt (s : ℝ) : ℝ := rim * exp (s / 100)

public theorem radiusAt_pos (s : ℝ) : 0 < radiusAt s :=
  mul_pos rim_pos (exp_pos _)

@[simp] public theorem radiusAt_zero : radiusAt 0 = rim := by
  simp [radiusAt]

public theorem radiusAt_strictMono : StrictMono radiusAt :=
  fun _ _ h => mul_lt_mul_of_pos_left
    (exp_lt_exp.mpr <| by linarith) rim_pos

variable {x : V 3} {s : ℝ}

public theorem radClock_eq_log (h : 1 / 32 ≤ rad x) :
    radClock x = 100 * log (8 * rad x) := by
  rw [radClock, clip_hi (by linarith)]

public theorem radiusAt_large (hs : -75 ≤ s) : 1 / 32 ≤ radiusAt s := by
  unfold radiusAt rim
  linarith [Real.add_one_le_exp (s / 100)]

private theorem radClock_small (h : rad x < 1 / 32) : radClock x < -75 := by
  unfold radClock
  linarith [log_le_sub_one_of_pos (clip_pos (8 * rad x)),
    clip_lt (show 8 * rad x < 1 / 4 by linarith)]

public theorem large_of_radClock (h : -75 ≤ radClock x) : 1 / 32 ≤ rad x :=
  le_of_not_gt fun h' => h.not_gt (radClock_small h')

public theorem radiusAt_radClock (h : 1 / 32 ≤ rad x) :
    radiusAt (radClock x) = rad x := by
  have e : radClock x / 100 = log (8 * rad x) := by rw [radClock_eq_log h]; ring
  rw [radiusAt, e, exp_log (by linarith), rim]
  ring

public theorem radClock_le_iff (hs : -75 ≤ s) : radClock x ≤ s ↔ rad x ≤ radiusAt s := by
  rcases lt_or_ge (rad x) (1 / 32) with h | h
  · exact iff_of_true ((radClock_small h).le.trans hs) (h.le.trans (radiusAt_large hs))
  · rw [← radiusAt_strictMono.le_iff_le, radiusAt_radClock h]

public theorem le_radClock_iff (hs : -75 ≤ s) : s ≤ radClock x ↔ radiusAt s ≤ rad x := by
  rcases lt_or_ge (rad x) (1 / 32) with h | h
  · exact iff_of_false ((radClock_small h).trans_le hs).not_ge
      (h.trans_le (radiusAt_large hs)).not_ge
  · rw [← radiusAt_strictMono.le_iff_le, radiusAt_radClock h]

public theorem radClock_eq_iff (hs : -75 ≤ s) : radClock x = s ↔ rad x = radiusAt s := by
  rw [le_antisymm_iff, radClock_le_iff hs, le_radClock_iff hs, ← le_antisymm_iff]

public theorem radClock_nonpos : radClock x ≤ 0 ↔ rad x ≤ rim := by
  rw [radClock_le_iff (by norm_num), radiusAt_zero]

public theorem radClock_nonneg : 0 ≤ radClock x ↔ rim ≤ rad x := by
  rw [le_radClock_iff (by norm_num), radiusAt_zero]

public theorem radClock_eq_zero : radClock x = 0 ↔ rad x = rim := by
  rw [radClock_eq_iff (by norm_num), radiusAt_zero]

/-! ## Switching chambers -/

/-- Coordinate change between chamber charts ($\tau,x$ to $t,x$ and vice versa). -/
@[expose] public def switch (p : V 4) : V 4 := tx (radClock (sp p) - p 0) (sp p)

@[simp] public theorem switch_tx (t : ℝ) (x : V 3) : switch (tx t x) = tx (radClock x - t) x := by
  simp [switch]

public theorem switch_time (p : V 4) : switch p 0 = radClock (sp p) - p 0 :=
  rfl

@[simp] public theorem sp_switch (p : V 4) : sp (switch p) = sp p :=
  sp_tx _ _

@[simp] public theorem switch_switch (p : V 4) : switch (switch p) = p := by
  rw [switch, switch_time, sp_switch, sub_sub_cancel, tx_sp]

public theorem contDiff_switch : ContDiff ℝ ∞ switch := by
  have hp : ContDiff ℝ ∞ (sp : V 4 → V 3) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ
  exact (txCLE 3).contDiff.comp <|
    ((contDiff_radClock.comp hp).sub (contDiff_apply ℝ ℝ 0)).prodMk hp

public theorem continuous_switch : Continuous switch :=
  contDiff_switch.continuous

@[expose] public def switchHomeomorph : V 4 ≃ₜ V 4 where
  toFun := switch
  invFun := switch
  left_inv := switch_switch
  right_inv := switch_switch
  continuous_toFun := continuous_switch
  continuous_invFun := continuous_switch

public theorem switch_add {v : V 4} (hv : sp v = 0) (p : V 4) :
    switch (p + v) = switch p - v := by
  have he : sp (p + v) = sp p := show sp p + sp v = _ by rw [hv, add_zero]
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [switch_time, he, Pi.add_apply, Pi.sub_apply, switch_time, sub_add_eq_sub_sub]
  | succ i =>
    change sp (switch (p + v)) i = sp (switch p) i - sp v i
    rw [sp_switch, he, sp_switch, hv, Pi.zero_apply, sub_zero]

public theorem fderiv_switch_eq {p q : V 4} (h : sp p = sp q) :
    fderiv ℝ switch p = fderiv ℝ switch q := by
  have hv : sp (p - q) = 0 := show sp p - sp q = 0 from sub_eq_zero.mpr h
  rw [← add_sub_cancel q p, ← fderiv_comp_add_right]
  simp only [switch_add hv, fderiv_sub_const]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

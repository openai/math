module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# A chamber clock form

To pace trajectories coherently we define a positive clock form on the
two-chamber geometry:

* Use the exact chamber times away from the overlap.
* Use τ+t in a central band.

Thus on outward paced curves, log-radius change is within a uniformly
bounded distance of the time duration. Also package a degree-two signed
function A, to use for escape. Along paced curves we have A' ≥ 2|A|
and A' > 0.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Timer

set_option autoImplicit false

open SmoothBranching.Extensions
open scoped RealArith
open Cyl World Real _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

/-! ## Sides and core regions -/

def chamber : Bool → Ch
  | false => .i
  | true => .d

def sign (b : Bool) : ℝ := (chamber b).sgn

@[simp] theorem sign_false : sign false = -1 := rfl
@[simp] theorem sign_true : sign true = 1 := rfl
@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> simp
@[simp] theorem sq_sign (b : Bool) : sign b ^ 2 = 1 := by cases b <;> simp
@[simp] theorem sign_sign (b : Bool) : sign b * sign b = 1 := by cases b <;> simp
@[simp] theorem sign_not (b : Bool) : sign (!b) = - sign b := by cases b <;> simp

def core : Bool → Set (V 3)
  | false => coreI
  | true => coreD

theorem compact_core (b : Bool) : IsCompact (core b) := by
  cases b
  · exact isCompact_coreI
  · exact isCompact_coreD

variable {g : Fabric} {x v : V 4} {b : Bool}

theorem core_face (h : Base g) (hx : sp x ∈ core b) : x ∈ face (chamber b) g := by
  cases b
  · exact h.face_i (le_trans hx (by norm_num))
  · have hr : radiusD < diskRadius 0.112 :=
      diskRadius_strictAntiOn (show 0 < (0.112 : ℝ) by norm_num)
        (show 0 < (0.115 : ℝ) by norm_num) (by norm_num)
    exact h.face_d (le_trans hx hr.le)

theorem core_ma {ν : ℝ} (h : Ma ν g) (b : Bool) :
    Freq ν (back (chamber b) g) (core b) := by
  cases b
  · exact h.i
  · exact h.d

theorem core_gentle {k : ℕ} (h : Gentle k g) (b : Bool) :
    Calm (1 / (k + 5 : ℝ)) (back (chamber b) g) (core b) := by
  cases b
  · exact h.i
  · exact h.d

/-! ## Smooth clipping -/

def cap (r : ℝ) :=
  1 / 2 - (1 / 2 - r) * smoothTransition (4 * (1 / 2 - r))

private theorem cd_cap : ContDiff ℝ ∞ cap :=
  contDiff_const.sub ((contDiff_const.sub contDiff_id).mul
    (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))

variable {r s : ℝ}

private theorem cap_small (hr : r ≤ 1 / 4) : cap r = r := by
  rw [cap, smoothTransition.one_of_one_le (by rarith [hr])]
  rarith

private theorem cap_large (hr : 1 / 2 ≤ r) : cap r = 1 / 2 := by
  rw [cap, smoothTransition.zero_of_nonpos (by rarith [hr])]
  rarith

private theorem cap_mono : Monotone cap := by
  intro r s hs
  rcases le_total (1 / 2) r with hr | hr
  · rw [cap_large hr, cap_large (hr.trans hs)]
  unfold cap
  refine sub_le_sub_left (mul_le_mul (sub_le_sub_left hs _)
    (smoothTransition.monotone (by rarith [hs]))
    (smoothTransition.nonneg _) (sub_nonneg.mpr hr)) _

def trim (r : ℝ) := -cap (-cap r)

private theorem cd_trim : ContDiff ℝ ∞ trim := (cd_cap.comp cd_cap.neg).neg

private theorem trim_mono : Monotone trim :=
  fun _ _ h => neg_le_neg (cap_mono (neg_le_neg (cap_mono h)))

private theorem trim_lo (h : r ≤ -(1 / 2)) : trim r = -(1 / 2) := by
  rw [trim, cap_small (r := r) (by rarith [h]), cap_large (by rarith [h])]

private theorem trim_hi (h : 1 / 2 ≤ r) : trim r = 1 / 2 := by
  rw [trim, cap_large h, cap_small (by norm_num), neg_neg]

private theorem trim_id (h : |r| ≤ 1 / 4) : trim r = r := by
  rw [trim, cap_small (abs_le.mp h).2, cap_small (by rarith [(abs_le.mp h).1]), neg_neg]

private theorem trim_of_small (h : |trim r| < 1 / 4) : trim r = r := by
  apply trim_id
  rw [abs_lt] at h
  refine abs_le.mpr ⟨le_of_not_gt fun hr => h.1.not_ge ?_, le_of_not_gt fun hr => h.2.not_ge ?_⟩
  · exact (trim_mono hr.le).trans_eq (trim_id (by norm_num))
  · exact (trim_id (by norm_num)).symm.trans_le (trim_mono hr.le)

private theorem trim_bound (r : ℝ) : |trim r| ≤ 1 / 2 := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact (trim_lo (min_le_left _ r)).symm.trans_le (trim_mono (min_le_right ..))
  · exact (trim_mono (le_max_right (1 / 2) _)).trans_eq (trim_hi (le_max_left ..))

/-! ## Crossing coordinate -/

def raw (x : V 4) : ℝ := radClock (sp (toI x))

open Classical in
/-- Smoothly clipped true radial clock. -/
def w (x : V 4) : ℝ := if x ∈ domI then trim (raw x) else 1 / 2

theorem w_bound (x : V 4) : |w x| ≤ 1 / 2 := by
  unfold w
  split
  · exact trim_bound _
  · norm_num

private theorem w_eq (hx : x ∈ domI) : w x = trim (raw x) :=
  ite_eq_left hx

private theorem w_top (hx : cut 0.126 ≤ lat x) : w x = 1 / 2 := by
  by_cases h : x ∈ domI
  · rw [w_eq h]
    refine trim_hi ((le_radClock_iff (by norm_num)).mpr ?_)
    rw [← ofI_toI h] at hx
    exact radiusAt_half.le.trans ((le_lat_ofI radiusAt_half.le).mp hx)
  · exact ite_eq_right h

theorem cd_w (hx : x ∈ X) : ContDiffAt ℝ ∞ w x := by
  by_cases hi : x ∈ domI
  · have hc : ContDiffAt ℝ ∞ raw x := contDiff_radClock.contDiffAt.comp x
      (contDiff_sp.contDiffAt.comp x (contDiffAt_toI hi))
    refine (cd_trim.contDiffAt.comp x hc).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_domI.mem_nhds hi] with y hy
    exact w_eq hy
  have ht : cut 0.126 < lat x := (cut_lt_one (by norm_num)).trans_le
    (le_of_not_gt fun h => hi (mem_domI_of_lat hx h))
  refine (contDiffAt_const (c := 1 / 2)).congr_of_eventuallyEq ?_
  have hc : ContinuousAt lat x := (contDiffAt_lat (k := ∞) hx).continuousAt
  filter_upwards [hc.eventually (le_mem_nhds ht)] with y hy
  exact w_top hy

private theorem domI_scale (hr : 0 < r) : r • x ∈ domI ↔ x ∈ domI := by
  simp [domI, sp_smul, smul_eq_mul, hr.ne', mul_neg_iff, hr, hr.not_gt]

theorem w_scale (hr : 0 < r) (x : V 4) : w (r • x) = w x := by
  by_cases hx : x ∈ domI
  · rw [w_eq ((domI_scale hr).mpr hx), w_eq hx, ← exp_log hr,
      raw, toI_exp_smul hx, sp_tx, raw]
  · simp [w, hx, domI_scale hr]

private theorem sign_qI (r : ℝ) :
    (0 < trim r ↔ 0 < qI r) ∧ (trim r = 0 ↔ qI r = 0) := by
  have hz : trim r = 0 → r = 0 := by
    intro h
    exact (trim_of_small (by rw [h]; norm_num)).symm.trans h
  have h0 : trim 0 = 0 := trim_id (by norm_num)
  have hq : qI r = blend r * (exp r + 1) - 1 := by unfold qI; rarith
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have ht : trim r < 0 := ((trim_mono hr.le).trans_eq h0).lt_of_ne (mt hz hr.ne)
    have h : blend r ≤ 1 / 2 := (monotone_blend hr.le).trans_eq blend_zero
    have hq' : qI r < 0 := by
      rarith [hq, mul_le_mul_of_nonneg_right h (show 0 ≤ exp r + 1 by positivity),
        exp_lt_one_iff.mpr hr]
    simp [ht.not_gt, hq'.not_gt, ht.ne, hq'.ne]
  · norm_num [h0, hq, blend_zero]
  · have ht : 0 < trim r :=
      (h0.symm.trans_le (trim_mono hr.le)).lt_of_ne' (mt hz hr.ne')
    have h : 1 / 2 ≤ blend r := blend_zero.symm.trans_le (monotone_blend hr.le)
    have hq' : 0 < qI r := by
      rarith [hq, mul_le_mul_of_nonneg_right h (show 0 ≤ exp r + 1 by positivity),
        one_lt_exp_iff.mpr hr]
    simp [ht, hq', ht.ne', hq'.ne']

private theorem axis_pos (hx : x ∈ X) (hi : x ∉ domI) : sp x = 0 ∧ 0 < x 0 := by
  have hs : sp x = 0 := by_contra fun h => hi (.inl h)
  exact ⟨hs, ((dom_cover hx).resolve_left hi).resolve_left (not_not.mpr hs)⟩

theorem w_sign (hx : x ∈ X) : (0 < w x ↔ 0 < x 0) ∧ (w x = 0 ↔ x 0 = 0) := by
  by_cases hi : x ∈ domI
  · have he : x 0 = exp (-(toI x 0)) * qI (raw x) := by
      conv_lhs => rw [← ofI_toI hi]
      simp [ofI, smul_eq_mul, raw]
    rw [w_eq hi, he, mul_pos_iff_of_pos_left (exp_pos _), mul_eq_zero,
      or_iff_right (exp_ne_zero _)]
    exact sign_qI _
  · have hp := (axis_pos hx hi).2
    norm_num [w, hi, hp, hp.ne']

/-! ## Side membership and chamber clocks -/

def Side (b : Bool) (x : V 4) : Prop := -(1 / 2) < sign b * w x

def time (b : Bool) (x : V 4) : ℝ := coords (chamber b) x 0

private theorem side_i (hs : Side false x) :
    x ∈ domI ∧ sp (toI x) ∈ coreI := by
  have h : w x < 1 / 2 := by simpa [Side] using hs
  have hi : x ∈ domI := by_contra fun hn => h.ne (ite_eq_right hn)
  have hr : raw x ≤ 1 / 2 := le_of_not_ge fun h' => h.ne ((w_eq hi).trans (trim_hi h'))
  exact ⟨hi, ((radClock_le_iff (by norm_num)).mp hr).trans
    (radiusAt_half.le.trans (by norm_num))⟩

private theorem overlap (hi : x ∈ domI) (hs : Side true x) :
    (x ∈ domD ∧ sp (toD x) ∈ coreD) ∧
      w x = trim (time false x + time true x) := by
  have h : -(1 / 2) < w x := by simpa [Side] using hs
  rw [w_eq hi] at h
  have hr : -(1 / 2) ≤ raw x := le_of_not_ge fun h' => h.ne' (trim_lo h')
  have hlo : 0.115 ≤ rad (sp (toI x)) := by
    apply le_trans _ ((le_radClock_iff (by norm_num)).mp hr)
    unfold radiusAt rim
    linarith only [add_one_le_exp (-(1 / 2) / 100)]
  have hne := rad_pos_iff.mp ((show 0 < (0.115 : ℝ) by norm_num).trans_le hlo)
  let u := tx (raw x - toI x 0) (toDisk (sp (toI x)))
  have he : ofD u = x := by
    dsimp only [u]
    rw [raw, radClock_eq (le_trans (by norm_num) hlo), ← ofI_eq_ofD _ hne, tx_sp, ofI_toI hi]
  have hd : x ∈ domD := he ▸ ofD_mem u
  have hd' : toD x = u := by rw [← he, toD_ofD]
  refine ⟨⟨hd, ?_⟩, ?_⟩
  · rw [hd']
    change rad (sp (tx _ _)) ≤ radiusD
    rw [sp_tx, rad_toDisk]
    exact diskRadius_strictAntiOn.antitoneOn (show 0 < (0.115 : ℝ) by norm_num)
      (rad_pos_iff.mpr hne) hlo
  · change w x = trim (toI x 0 + toD x 0)
    rw [hd']
    simpa [u] using w_eq hi

theorem Side.info (hs : Side b x) (hx : x ∈ X) :
    x ∈ dom (chamber b) ∧ sp (coords (chamber b) x) ∈ core b := by
  cases b
  · exact side_i hs
  · by_cases hi : x ∈ domI
    · exact (overlap hi hs).1
    have hd := (dom_cover hx).resolve_left hi
    refine ⟨hd, ?_⟩
    have h := (axis_pos hx hi).1
    rw [← ofD_toD hd, sp_ofD, smul_eq_zero, or_iff_right (exp_ne_zero _)] at h
    change rad (sp (toD x)) ≤ radiusD
    rw [h, rad_zero]
    exact (diskRadius_pos (show 0 < (0.115 : ℝ) by norm_num)).le

theorem Side.cd (hs : Side b x) (hx : x ∈ X) :
    ContDiffAt ℝ ∞ (time b) x :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.comp x (contDiffAt_coords (hs.info hx).1)

theorem Side.rising (hs : Side b x) (hg : Base g) (hx : x ∈ X) :
    Rising (Cone.ofSlice (met g x)) x (time b) := by
  obtain ⟨hm, hc⟩ := hs.info hx
  exact (rising_coords hm (hasFDerivAt_apply _ _).differentiableAt).mpr <|
    rising_time.mpr (core_face hg hc)

theorem Side.time_scale (hs : Side b x) (hx : x ∈ X) (r : ℝ) :
    time b (exp r • x) = time b x + sign b * r := by
  have hm := (hs.info hx).1
  cases b
  · change toI _ 0 = toI x 0 + _; simp [toI_exp_smul hm, sub_eq_add_neg]
  · change toD _ 0 = toD x 0 + _; simp [toD_exp_smul hm]

theorem Side.eventually (hs : Side b x) (hx : x ∈ X) : ∀ᶠ y in 𝓝 x, Side b y :=
  ((cd_w hx).continuousAt.const_mul _).eventually (lt_mem_nhds hs)

theorem Side.d_scale (hs : Side b x) (hx : x ∈ X) (r : ℝ) (v : V 4) :
    fderiv ℝ (time b) (exp r • x) (exp r • v) = fderiv ℝ (time b) x v := by
  have he : (fun y => time b (exp r • y)) =ᶠ[𝓝 x] (fun y => time b y + sign b * r) := by
    filter_upwards [hs.eventually hx, isOpen_X.mem_nhds hx] with y hy hm
    exact hy.time_scale hm r
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, fderiv_add_const] at h
  rw [map_smul]
  exact DFunLike.congr_fun h v

theorem side_interior (b : Bool) (h : |w x| < 1 / 2) : Side b x :=
  (abs_lt.mp (show |sign b * w x| < 1 / 2 by simpa [abs_mul] using h)).1

private theorem w_inside (h : |w x| < 1 / 2) :
    w x = trim (time false x + time true x) :=
  (overlap (side_i (side_interior _ h)).1 (side_interior _ h)).2

theorem w_middle (h : |w x| < 1 / 4) :
    w x = time false x + time true x :=
  let e := w_inside (h.trans (by norm_num))
  e.trans (trim_of_small (e ▸ h))

theorem dw_middle (h : |w x| < 1 / 4) (hx : x ∈ X) :
    fderiv ℝ w x v = fderiv ℝ (time false) x v + fderiv ℝ (time true) x v := by
  have he : w =ᶠ[𝓝 x] time false + time true := by
    filter_upwards [(cd_w hx).continuousAt.abs.eventually (gt_mem_nhds h)] with y hy
    exact w_middle hy
  have hd := fun b => ((side_interior b (h.trans (by norm_num))).cd hx).differentiableAt (by simp)
  rw [he.fderiv_eq, fderiv_add (hd _) (hd _)]
  rfl

structure Forward (g : Fabric) (x v : V 4) : Prop where
  base : Base g
  mem : x ∈ X
  causal : (Cone.ofSlice (met g x)).causal v
  ne : v ≠ 0

theorem Forward.dt_pos (hv : Forward g x v) (hs : Side b x) :
    0 < fderiv ℝ (time b) x v :=
  hs.rising hv.base hv.mem v hv.causal hv.ne

theorem Forward.dw (hv : Forward g x v) : 0 ≤ fderiv ℝ w x v := by
  rcases (w_bound x).eq_or_lt with h | h
  · have hz : fderiv ℝ w x = 0 := by
      rcases (abs_eq (by norm_num)).mp h with h | h
      · exact IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y =>
          (abs_le.mp (w_bound y)).2.trans_eq h.symm)
      · exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y =>
          h.trans_le (abs_le.mp (w_bound y)).1)
    rw [hz]
    exact le_rfl
  have hs := fun b => side_interior b h
  have hd := fun b => (((hs b).cd hv.mem).differentiableAt (by simp)).hasFDerivAt
  have hc := (cd_trim.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
    ((hd false).add (hd true))
  have he : w =ᶠ[𝓝 x] trim ∘ (time false + time true) := by
    filter_upwards [(cd_w hv.mem).continuousAt.abs.eventually (gt_mem_nhds h)] with y hy
    exact w_inside hy
  rw [(hc.congr_of_eventuallyEq he).fderiv, smul_apply,
    add_apply, smul_eq_mul]
  exact mul_nonneg trim_mono.deriv_nonneg (add_pos (hv.dt_pos (hs _)) (hv.dt_pos (hs _))).le

/-! ## Pace form and signed weight -/

def theta (a : ℝ) := smoothTransition (32 * a + 2)

def formPart (b : Bool) (x : V 4) : V 4 →L[ℝ] ℝ :=
  theta (sign b * w x) • fderiv ℝ (time b) x

def form (x : V 4) : V 4 →L[ℝ] ℝ := formPart false x + formPart true x

def weight (b : Bool) (x : V 4) : ℝ :=
  theta (sign b * w x / 2) * exp (2 * sign b * time b x)

def part (b : Bool) (x : V 4) := sign b * weight b x

def A (x : V 4) := part false x + part true x

def a (x : V 4) := exp (-2 * ell x) * A x

private theorem theta_lo (h : r ≤ -(1 / 16)) : theta r = 0 :=
  smoothTransition.zero_of_nonpos (by rarith [h])

private theorem theta_hi (h : -(1 / 32) ≤ r) : theta r = 1 :=
  smoothTransition.one_of_one_le (by rarith [h])

private theorem theta_nonneg (r : ℝ) : 0 ≤ theta r := smoothTransition.nonneg _

private theorem theta_le (r : ℝ) : theta r ≤ 1 := smoothTransition.le_one _

private theorem theta_mono : Monotone theta :=
  fun _ _ h => smoothTransition.monotone (by rarith [h])

private theorem cd_theta : ContDiff ℝ ∞ theta :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem form_eq (b : Bool) : form x = formPart b x + formPart (!b) x := by
  cases b
  · rfl
  · exact add_comm ..

theorem A_eq (b : Bool) : A x = part b x + part (!b) x := by
  cases b
  · rfl
  · exact add_comm ..

private theorem form_zero (h : sign b * w x ≤ -(1 / 16)) : formPart b x = 0 := by
  rw [formPart, theta_lo h, zero_smul]

private theorem part_zero (h : sign b * w x ≤ -(1 / 8)) : part b x = 0 := by
  rw [part, weight, theta_lo (by rarith [h]), zero_mul, mul_zero]

private theorem outside (hx : x ∈ X) (hs : ¬Side b x) :
    ∀ᶠ y in 𝓝 x, sign b * w y ≤ -(1 / 8) :=
  let h : sign b * w x ≤ -(1 / 2) := not_lt.mp hs
  ((cd_w hx).continuousAt.const_mul _).eventually
    (ge_mem_nhds (h.trans_lt (by norm_num)))

theorem cd_form (hx : x ∈ X) : ContDiffAt ℝ ∞ form x := by
  have hc (b : Bool) : ContDiffAt ℝ ∞ (formPart b) x := by
    by_cases hs : Side b x
    · exact (cd_theta.contDiffAt.comp x (contDiffAt_const.mul (cd_w hx))).smul
        ((hs.cd hx).fderiv_right (by simp))
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [outside hx hs] with y hy
    exact form_zero (hy.trans (by norm_num))
  exact (hc false).add (hc true)

private theorem part_zero_ev (hx : x ∈ X) (hs : ¬ Side b x) : part b =ᶠ[𝓝 x] fun _ => 0 :=
  (outside hx hs).mono fun _ => part_zero

private theorem cd_part (b : Bool) (hx : x ∈ X) : ContDiffAt ℝ ∞ (part b) x := by
  by_cases hs : Side b x
  · exact contDiffAt_const.mul ((cd_theta.contDiffAt.comp x
      ((contDiffAt_const.mul (cd_w hx)).div_const _)).mul
      (contDiffAt_const.mul (hs.cd hx)).exp)
  · exact contDiffAt_const.congr_of_eventuallyEq (part_zero_ev hx hs)

theorem cd_A (hx : x ∈ X) : ContDiffAt ℝ ∞ A x :=
  (cd_part false hx).add (cd_part true hx)

theorem cd_a (hx : x ∈ X) : ContDiffAt ℝ ∞ a x :=
  (contDiffAt_const.mul (contDiffAt_ell hx)).exp.mul (cd_A hx)

theorem ell_scale {n : ℕ} {x : V n} (hx : x ≠ 0) (hr : 0 < r) :
    ell (r • x) = log r + ell x := by
  rw [ell, rad_smul, abs_of_pos hr, log_mul hr.ne' (rad_pos_iff.mpr hx).ne', ell]

theorem a_scale (hr : 0 < r) (x : V 4) : a (r • x) = a x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨r, rfl⟩ := (show ∃ s, exp s = r from ⟨_, exp_log hr⟩)
  have hp (b : Bool) : part b (exp r • x) = exp (2 * r) * part b x := by
    simp only [part, weight, w_scale hr]
    by_cases hs : Side b x
    · rw [hs.time_scale hx,
        show 2 * sign b * (time b x + sign b * r) = 2 * sign b * time b x + 2 * r by
          cases b <;> simp <;> rarith,
        exp_add]
      rarith
    · have h : sign b * w x ≤ -(1 / 2) := not_lt.mp hs
      rw [theta_lo (by rarith [h])]
      simp
  rw [a, a, A, A, hp, hp, ← mul_add, ← mul_assoc, ← exp_add, ell_scale hx hr, log_exp,
    show -2 * (r + ell x) + 2 * r = -2 * ell x by rarith]

theorem form_scale (hx : x ∈ X) (hr : 0 < r) (v : V 4) :
    form (r • x) (r • v) = form x v := by
  obtain ⟨r, rfl⟩ := (show ∃ s, exp s = r from ⟨_, exp_log hr⟩)
  have hp (b : Bool) :
      formPart b (exp r • x) (exp r • v) = formPart b x v := by
    rw [formPart, formPart, w_scale hr]
    by_cases hs : Side b x
    · rw [smul_apply, smul_apply, hs.d_scale hx]
    · have h : sign b * w x ≤ -(1 / 2) := not_lt.mp hs
      rw [theta_lo (by rarith [h])]
      simp
  rw [form, form, add_apply, add_apply, hp, hp]

theorem form_outer (h : 1 / 16 ≤ sign b * w x) :
    form x = fderiv ℝ (time b) x := by
  rw [form_eq b, form_zero (b := !b) (by rw [sign_not]; rarith [h]), add_zero,
    formPart, theta_hi (by rarith [h]), one_smul]

theorem exists_sign (r : ℝ) : ∃ b : Bool, 0 ≤ sign b * r := by
  rcases le_total 0 r with h | h
  · exact ⟨true, by simpa⟩
  · exact ⟨false, by simpa⟩

theorem form_band (hx : x ∈ X) (h : |w x| ≤ 1 / 32) :
    fderiv ℝ w x v = form x v := by
  rw [form, formPart, formPart, theta_hi (by simpa using (abs_le.mp h).2),
    theta_hi (by simpa using (abs_le.mp h).1), one_smul, one_smul, add_apply]
  exact dw_middle (h.trans_lt (by norm_num)) hx

namespace Forward
variable (hv : Forward g x v)
include hv

private theorem part_nonneg (b : Bool) : 0 ≤ formPart b x v := by
  by_cases hs : Side b x
  · rw [formPart, smul_apply, smul_eq_mul]
    exact mul_nonneg (theta_nonneg _) (hv.dt_pos hs).le
  · have h : sign b * w x ≤ -(1 / 2) := not_lt.mp hs
    rw [form_zero (h.trans (by norm_num))]
    exact le_rfl

theorem form_pos : 0 < form x v := by
  obtain ⟨b, h⟩ := exists_sign (w x)
  rw [form_eq b, add_apply]
  refine add_pos_of_pos_of_nonneg ?_ (hv.part_nonneg _)
  rw [formPart, theta_hi (by rarith [h]), one_smul]
  exact hv.dt_pos (by unfold Side; rarith [h])

theorem form_le_dw (h : |w x| ≤ 1 / 8) : form x v ≤ fderiv ℝ w x v := by
  have hp (b : Bool) : formPart b x v ≤ fderiv ℝ (time b) x v := by
    rw [formPart, smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left
      (hv.dt_pos (side_interior _ (h.trans_lt (by norm_num)))).le (theta_le _)
  rw [form, add_apply, dw_middle (h.trans_lt (by norm_num)) hv.mem]
  exact add_le_add (hp _) (hp _)

theorem form_compare (h : -(1 / 8) ≤ sign b * w x) :
    |fderiv ℝ (time b) x v - form x v| ≤ fderiv ℝ w x v := by
  rcases le_total (sign b * w x) (1 / 8) with h'|h'
  · have hw : |w x| ≤ 1 / 8 := by
      simpa [abs_mul] using abs_le.mpr ⟨h, h'⟩
    have hp (i : Bool) := hv.dt_pos (side_interior i (hw.trans_lt (by norm_num)))
    refine abs_le.mpr ⟨by rarith [hp b, hv.form_le_dw hw], ?_⟩
    apply (sub_le_self _ hv.form_pos.le).trans
    rw [dw_middle (hw.trans_lt (by norm_num)) hv.mem]
    cases b
    · exact le_add_of_nonneg_right (hp _).le
    · exact le_add_of_nonneg_left (hp _).le
  · rw [form_outer ((show (1 : ℝ) / 16 ≤ 1 / 8 by norm_num).trans h'), sub_self, abs_zero]
    exact hv.dw

end Forward

/-! ## Weight growth -/

private theorem weight_nn (b : Bool) (x : V 4) : 0 ≤ weight b x :=
  mul_nonneg (theta_nonneg _) (exp_pos _).le

private theorem weight_full (h : -(1 / 16) ≤ sign b * w x) :
    weight b x = exp (2 * sign b * time b x) := by
  rw [weight, theta_hi (by rarith [h]), one_mul]

private theorem weight_op (h : -(1 / 16) ≤ sign b * w x) :
    weight (!b) x ≤ 2 * weight b x := by
  rcases le_total (1 / 8) (sign b * w x) with h'|h'
  · rw [weight, theta_lo (by rw [sign_not]; rarith [h']), zero_mul]
    exact mul_nonneg (by norm_num) (weight_nn _ _)

  have hw : |w x| < 1 / 4 := by
    have : |sign b * w x| < 1 / 4 := abs_lt.mpr ⟨by rarith [h], by rarith [h']⟩
    simpa [abs_mul] using this
  have e : w x = time b x + time (!b) x := by
    rw [w_middle hw]
    cases b
    · rfl
    · exact add_comm ..
  have he : exp (1 / 8) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [weight_full h, weight]
  apply (mul_le_of_le_one_left (exp_pos _).le (theta_le _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← exp_add, exp_le_exp, sign_not]
  rw [e] at h
  rarith [h]

private theorem abs_A (h : -(1 / 16) ≤ sign b * w x) : |A x| ≤ weight b x := by
  rw [A_eq b, part, part, sign_not, neg_mul, ← sub_eq_add_neg, ← mul_sub,
    abs_mul, abs_sign, one_mul]
  exact abs_le.mpr ⟨by rarith [weight_op h], sub_le_self _ (weight_nn _ _)⟩

namespace Forward
variable (hv : Forward g x v)
include hv

private theorem part_deriv (hs : Side b x) :
    2 * weight b x * fderiv ℝ (time b) x v ≤ fderiv ℝ (part b) x v := by
  have ht := (((hs.cd hv.mem).differentiableAt (by simp)).hasFDerivAt.const_mul
    (2 * sign b)).exp
  have hw := ((cd_w hv.mem).differentiableAt (by simp)).hasFDerivAt.const_mul (sign b)
  have hq := (cd_theta.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
    (((hasDerivAt_id' (sign b * w x)).div_const 2).comp_hasFDerivAt x hw)
  have hd := (hq.mul ht).const_mul (sign b)
  change HasFDerivAt (part b) _ x at hd
  rw [hd.fderiv]
  simp only [weight, smul_apply, smul_eq_mul, add_apply, Function.comp_apply]
  have h0 : 0 ≤ exp (2 * sign b * time b x) *
      (deriv theta (sign b * w x / 2) * (1 / 2 * fderiv ℝ w x v)) :=
    mul_nonneg (exp_pos _).le (mul_nonneg theta_mono.deriv_nonneg
      (mul_nonneg (by norm_num) hv.dw))
  cases b
  · simp only [sign_false] at h0 ⊢
    rarith [h0]
  · simp only [sign_true] at h0 ⊢
    rarith [h0]

private theorem part_deriv_nn (b : Bool) : 0 ≤ fderiv ℝ (part b) x v := by
  by_cases hs : Side b x
  · exact le_trans (mul_nonneg (mul_nonneg (by norm_num) (weight_nn ..))
      (hv.dt_pos hs).le) (hv.part_deriv hs)
  · rw [(part_zero_ev hv.mem hs).fderiv_eq, fderiv_fun_const]
    exact le_rfl

private theorem part_bound (b : Bool) :
    2 * |A x| * formPart b x v ≤ fderiv ℝ (part b) x v := by
  rcases le_total (sign b * w x) (-(1 / 16)) with h | h
  · rw [form_zero h, zero_apply, mul_zero]
    exact hv.part_deriv_nn _
  have hs : Side b x := lt_of_lt_of_le (by norm_num) h
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (abs_A h) (by norm_num)) ?_ (hv.part_nonneg _)
    (mul_nonneg (by norm_num) (weight_nn ..))) (hv.part_deriv hs)
  rw [formPart, smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left (hv.dt_pos hs).le (theta_le _)

theorem dA :
    0 < fderiv ℝ A x v ∧ 2 * |A x| * form x v ≤ fderiv ℝ A x v := by
  obtain ⟨b, h⟩ := exists_sign (w x)
  have hd := fun b => ((cd_part b hv.mem).differentiableAt (by simp)).hasFDerivAt
  have e : part b + part (!b) = A := funext fun _ => (A_eq b).symm
  have he := (hd b).add (hd (!b))
  rw [e] at he
  rw [he.fderiv, form_eq b, add_apply, add_apply, mul_add]
  have hs : Side b x := lt_of_lt_of_le (by norm_num) h
  refine ⟨add_pos_of_pos_of_nonneg (lt_of_lt_of_le ?_ (hv.part_deriv hs)) (hv.part_deriv_nn _),
    add_le_add (hv.part_bound _) (hv.part_bound _)⟩
  rw [weight_full (le_trans (by norm_num) h)]
  exact mul_pos (by positivity) (hv.dt_pos hs)

theorem da :
    let d := fderiv ℝ a x v + 2 * a x * fderiv ℝ ell x v
    0 < d ∧ 2 * |a x| * form x v ≤ d := by
  have he := (((contDiffAt_ell (m := ∞) hv.mem).differentiableAt
    (by simp)).hasFDerivAt.const_mul (-2)).exp
  have hd := he.mul ((cd_A hv.mem).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt a _ x at hd
  have h : fderiv ℝ a x v + 2 * a x * fderiv ℝ ell x v =
      exp (-2 * ell x) * fderiv ℝ A x v := by
    rw [hd.fderiv]
    simp only [a, smul_apply, smul_eq_mul, add_apply]
    rarith
  rw [h]
  refine ⟨mul_pos (exp_pos _) hv.dA.1, ?_⟩
  rw [a, abs_mul, abs_of_pos (exp_pos _)]
  exact le_trans (by rarith) (mul_le_mul_of_nonneg_left hv.dA.2 (exp_pos _).le)

end Forward

/-! ## Paced curves -/

def Paced (g : Fabric) (c : ℝ → V 4) : Prop :=
  ∀ t, ∃ v, HasDerivAt c v t ∧ Forward g (c t) v ∧ form (c t) v = 1

namespace Paced
variable {c : ℝ → V 4} (hp : Paced g c)
include hp

theorem mem (t : ℝ) : c t ∈ X :=
  let ⟨_, _, hv, _⟩ := hp t
  hv.mem

private theorem hd (t : ℝ) :
    ∃ d, HasDerivAt (w ∘ c) d t ∧ 0 ≤ d ∧ (|w (c t)| ≤ 1 / 8 → 1 ≤ d) := by
  obtain ⟨v, hc, hv, he⟩ := hp t
  exact ⟨_, ((cd_w hv.mem).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hc,
    hv.dw, fun h => he.symm.trans_le (hv.form_le_dw h)⟩

theorem mono : Monotone (w ∘ c) := by
  choose d hd h using hp.hd
  exact monotone_of_hasDerivAt_nonneg hd (fun t => (h t).1)

/-- A past tail lies in an open side where pace is exactly
chamber time. -/
theorem tail : ∃ (b : Bool) (u : ℝ), ∀ t ≤ u, 1 / 16 < sign b * w (c t) := by
  by_cases hn : ∃ t, w (c t) < -(1 / 16)
  · obtain ⟨u, hu⟩ := hn
    refine ⟨false, u, fun t ht => ?_⟩
    have hm : w (c t) ≤ w (c u) := hp.mono ht
    rw [sign_false]
    rarith [hm, hu]
  push Not at hn
  have hpos (t : ℝ) : 1 / 16 < w (c t) := by
    by_contra! ht
    choose d hd h using hp.hd
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ d (sub_one_lt t)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    have hm : w (c s) ≤ 1 / 16 := (hp.mono hs.2.le).trans ht
    have hl := (h s).2 (abs_le.mpr ⟨by rarith [hn s], by rarith [hm]⟩)
    simp only [Function.comp_apply, sub_sub_cancel, div_one] at he
    rarith [hl, ht, hn (t - 1), he]
  exact ⟨true, 0, fun t _ => by simpa using hpos t⟩

end Paced

private theorem mono_pair {s t : ℝ} (hle : s ≤ t) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Icc s t, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f s ≤ f t := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := deriv f) (convex_Icc s t)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (left_mem_Icc.mpr hle)
    (right_mem_Icc.mpr hle) hle
  · obtain ⟨_, hd, -⟩ := hf x hx
    exact hd.continuousAt.continuousWithinAt
  · obtain ⟨_, hd, -⟩ := hf x (interior_subset hx)
    rw [hd.deriv]
    exact hd.hasDerivWithinAt
  · obtain ⟨_, hd, hd'⟩ := hf x (interior_subset hx)
    rwa [hd.deriv]

private theorem abs_pair {s t : ℝ} (hle : s ≤ t) (f h : ℝ → ℝ)
    (hd : ∀ x ∈ Icc s t, ∃ d e, HasDerivAt f d x ∧ HasDerivAt h e x ∧ |d| ≤ e) :
    |f t - f s| ≤ h t - h s := by
  apply abs_le.mpr
  constructor
  · have hm : h s + f s ≤ h t + f t := mono_pair hle (fun x => h x + f x) (by
      intro x hx
      obtain ⟨_, _, hf, hh, hd⟩ := hd x hx
      exact ⟨_, hh.add hf, by rarith [(abs_le.mp hd).1]⟩)
    rarith [hm]
  · have hm := mono_pair hle (fun x => h x - f x) (fun x hx =>
      let ⟨_, _, hf, hh, e⟩ := hd x hx
      ⟨_, hh.sub hf, sub_nonneg.mpr (abs_le.mp e).2⟩)
    rarith [hm]

theorem Paced.clock_diff {c : ℝ → V 4} (hp : Paced g c)
    {s t : ℝ} (hle : s ≤ t)
    (hc : ∀ u ∈ Icc s t, -(1 / 8) ≤ sign b * w (c u)) :
    |(time b (c t) - t) - (time b (c s) - s)| ≤ 1 := by
  apply (abs_pair hle (fun u => time b (c u) - u) (w ∘ c) ?_).trans
  · simp only [Function.comp_apply]
    rarith [(abs_le.mp (w_bound (c s))).1, (abs_le.mp (w_bound (c t))).2]
  intro u hu
  obtain ⟨v, hd, hv, he⟩ := hp u
  have hs : Side b (c u) := lt_of_lt_of_le (by norm_num) (hc u hu)
  exact ⟨_, _, (((hs.cd hv.mem).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt u hd).sub (hasDerivAt_id' u),
    ((cd_w hv.mem).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u hd,
    he ▸ hv.form_compare (hc u hu)⟩

theorem ell_place (c : Ch) (s : ℝ) (x : V 3) :
    ell (place c (tx s x)) = c.sgn * s + ell (place c (tx 0 x)) := by
  have h := place_shift c (tx 0 x) s
  rw [← tx_add, zero_add, add_zero] at h
  rw [h, ell_scale (place_ne _ _) (exp_pos _), log_exp]

theorem ell_core_bound (b : Bool) :
    ∃ C : ℝ, ∀ s x, x ∈ core b →
      |ell (place (chamber b) (tx s x)) - sign b * s| ≤ C := by
  let c := chamber b
  have hc : Continuous (fun x : V 3 => ell (place c (tx 0 x))) :=
    continuous_iff_continuousAt.mpr fun x =>
      (contDiffAt_ell (m := ∞) (place_ne c _)).continuousAt.comp
        (f := fun x => place c (tx 0 x))
        ((contDiff_place c).continuous.continuousAt.comp (continuousAt_const.tx continuousAt_id))
  obtain ⟨C, hC⟩ := (compact_core b).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun s x hx => ?_⟩
  rw [ell_place, sign, add_sub_cancel_left]
  simpa [c] using hC x hx

theorem side_ell_bound (b : Bool) :
    ∃ C : ℝ, ∀ x ∈ X, Side b x → |ell x - sign b * time b x| ≤ C := by
  obtain ⟨C, hC⟩ := ell_core_bound b
  refine ⟨C, fun x hx hs => ?_⟩
  obtain ⟨hm, hh⟩ := hs.info hx
  simpa only [time, tx_sp, place_coords hm] using hC (time b x) _ hh

private theorem arc_bound (b : Bool) :
    ∃ C : ℝ, ∀ (g : Fabric) (c : ℝ → V 4), Paced g c →
      ∀ s t : ℝ, s ≤ t → (∀ u ∈ Icc s t, -(1 / 8) ≤ sign b * w (c u)) →
        |ell (c t) - ell (c s) - sign b * (t - s)| ≤ C := by
  obtain ⟨C, hC⟩ := side_ell_bound b
  refine ⟨2 * C + 1, fun g c hp s t hle hc => ?_⟩

  have he (u : ℝ) (hu : u ∈ Icc s t) :=
    abs_le.mp (hC _ (hp.mem u) (lt_of_lt_of_le (by norm_num) (hc u hu)))
  obtain ⟨a₁, a₂⟩ := he s (left_mem_Icc.mpr hle)
  obtain ⟨b₁, b₂⟩ := he t (right_mem_Icc.mpr hle)
  have hd : |sign b * ((time b (c t) - t) - (time b (c s) - s))| ≤ 1 := by
    simpa [abs_mul] using hp.clock_diff hle hc
  obtain ⟨d₁, d₂⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by rarith [b₁, a₂, d₁], by rarith [b₂, a₁, d₂]⟩

private theorem margin (b : Bool) :
    ∃ δ > 0, ∀ x ∈ X, -δ ≤ sign b * lat x → -(1 / 8) ≤ sign b * w x := by
  let K := {x : V 4 | rad x = 1}
  have hk : IsCompact K := isCompact_rad_eq _
  have hx : K ⊆ X := fun _ hx => rad_pos_iff.mp (one_pos.trans_eq
    (show rad _ = 1 from hx).symm)
  let f (x : V 4) := max (-(sign b * lat x)) (1 / 8 + sign b * w x)
  have hc : ContinuousOn f K := fun x hm => ContinuousAt.continuousWithinAt <|
    ((contDiffAt_lat (k := ∞) (hx hm)).continuousAt.const_mul _).neg.sup
      (((cd_w (hx hm)).continuousAt.const_mul _).const_add _)
  have hp (x : V 4) (hm : x ∈ K) : 0 < f x := by
    rcases lt_or_ge (sign b * lat x) 0 with h | h
    · exact (neg_pos.mpr h).trans_le (le_max_left ..)
    refine (add_pos_of_pos_of_nonneg (by norm_num) ?_).trans_le (le_max_right ..)
    have hl : lat x = x 0 := by rw [lat, show rad x = 1 from hm, div_one]
    obtain ⟨h₁, h₂⟩ := w_sign (hx hm)
    cases b
    · simp [hl] at h ⊢
      exact not_lt.mp (mt h₁.mp h.not_gt)
    · simp [hl] at h ⊢
      rcases h.eq_or_lt with h | h
      · exact (h₂.mpr h.symm).ge
      · exact (h₁.mpr h).le

  obtain ⟨δ, hδ, hf⟩ := hk.exists_forall_le' hc hp
  refine ⟨δ / 2, half_pos hδ, fun x hm hl => ?_⟩
  have hr := inv_pos.mpr (rad_pos_iff.mpr hm)
  have h := hf ((rad x)⁻¹ • x) (rad_dir hm)
  dsimp only [f] at h
  rw [w_scale hr, lat_smul hr, le_max_iff] at h
  rcases h with h | h
  · rarith [hδ, hl, h]
  · rarith [hδ, h]

theorem outward :
    ∃ δ > 0, ∃ C : ℝ, ∀ (g : Fabric) (c : ℝ → V 4), Paced g c →
      ∀ t : ℝ, -(δ * |t|) ≤ t * lat (c 0) →
        |ell (c t) - ell (c 0) - abs t| ≤ C := by
  obtain ⟨δi, hδi, hi⟩ := margin false
  obtain ⟨δd, hδd, hd⟩ := margin true
  obtain ⟨A, hA⟩ := arc_bound false
  obtain ⟨B, hB⟩ := arc_bound true
  refine ⟨min δi δd, lt_min hδi hδd, max (max A B) 0, fun g c hp t h => ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht] at h ⊢
    have hl : lat (c 0) ≤ min δi δd :=
      (mul_le_mul_iff_right₀ (neg_pos.mpr ht)).mp (by rarith [h])
    have hw := hi (c 0) (hp.mem 0) (by simpa using hl.trans (min_le_left ..))

    refine le_trans ?_ ((le_max_left A B).trans (le_max_left _ 0))
    rw [← abs_neg, show -(ell (c t) - ell (c 0) - -t) =
      ell (c 0) - ell (c t) - sign false * (0 - t) by rw [sign_false]; rarith]
    exact hA g c hp t 0 ht.le (fun u hu => hw.trans
      (mul_le_mul_of_nonpos_left (hp.mono hu.2) (by norm_num)))
  · simp
  · rw [abs_of_pos ht] at h ⊢
    have hl : -min δi δd ≤ lat (c 0) :=
      (mul_le_mul_iff_right₀ ht).mp (by rarith [h])
    have hw := hd (c 0) (hp.mem 0) (by simpa using
      (neg_le_neg (min_le_right ..)).trans hl)
    refine le_trans ?_ ((le_max_right A B).trans (le_max_left _ 0))
    simpa using hB g c hp 0 t ht.le (fun u hu => hw.trans
      (mul_le_mul_of_nonneg_left (hp.mono hu.1) (by norm_num)))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Timer

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreFlightDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Pulse scale geometry (Mj, Mk)

In synthetic coordinates `z`, ray tubes, radius `R`, thin scale `d`.
The same functions are used for flat templates (r=1) and curved pulses (r small).
The direction `bearing` points to the future on **both** cones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Matrix _root_.Filter _root_.Set Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise _root_.ContDiff

sb_fix_matrix

variable {h : Half} {z : V 4} {r a : ℝ}

def ρ (z : V 4) : ℝ := rad (sp z)

def bearing (h : Half) (z : V 4) : V 3 := h.sign • dir (sp z)

def s (h : Half) (z : V 4) : ℝ := z 0 - h.sign * ρ z

def put (h : Half) (u v : ℝ) (w : V 3) : V 4 :=
  tx (u + h.sign * v) ((h.sign * v) • w)

def Q (z : V 4) : ℝ := (z 0)^2 - ρ z ^ 2

def soft (r x : ℝ) : ℝ := √(r^2 + x^2)

/-- Radial scale. -/
def R (r : ℝ) (z : V 4) : ℝ := soft r (rad z)

/-- Thin scale. -/
def d (r : ℝ) (z : V 4) : ℝ := soft r (Q z / R r z)

def tail (r : ℝ) (z : V 4) : ℝ := Real.exp (R r z / √2)

def OnCone (h : Half) (r : ℝ) (z : V 4) : Prop :=
  16 * soft r (s h z) < ρ z

/-! ## Cone coordinates -/

lemma ρ_nonneg (z : V 4) : 0 ≤ ρ z := rad_nonneg _

lemma ρ_pos : 0 < ρ z ↔ sp z ≠ 0 := rad_pos_iff

lemma sign_abs (h : Half) : |h.sign| = 1 := by cases h <;> simp

lemma sign_sq (h : Half) : h.sign ^ 2 = 1 := by cases h <;> simp

lemma rad_bearing (h : Half) (hz : 0 < ρ z) : rad (bearing h z) = 1 := by
  rw [bearing, rad_smul, sign_abs, one_mul, rad_dir (ρ_pos.mp hz)]

lemma s_op (h : Half) (z : V 4) : s h.op z = z 0 + h.sign * ρ z := by
  rw [s, Half.sign_op]; rarith

lemma s_mul_op (h : Half) (z : V 4) : s h z * s h.op z = Q z := by
  rw [s_op, s, Q]
  rarith [sign_sq h * (ρ z ^ 2)]

lemma bearing_op (h : Half) (z : V 4) : bearing h.op z = -bearing h z := by
  simp only [bearing, Half.sign_op, neg_smul]

lemma put_s (h : Half) (z : V 4) : put h (s h z) (ρ z) (bearing h z) = z := by
  rw [put, s, sub_add_cancel, bearing, smul_smul,
    show h.sign * ρ z * h.sign = ρ z by rarith [sign_sq h * ρ z],
    ρ, rad_smul_dir, tx_sp]

variable {u v : ℝ} {w : V 3}

lemma ρ_put (hv : 0 ≤ v) (hw : rad w = 1) : ρ (put h u v w) = v := by
  rw [ρ, put, sp_tx, rad_smul, abs_mul, sign_abs, abs_of_nonneg hv, hw, one_mul, mul_one]

lemma s_put (hv : 0 ≤ v) (hw : rad w = 1) : s h (put h u v w) = u := by
  rw [s, ρ_put hv hw, put, tx_zero, add_sub_cancel_right]

lemma bearing_put (hv : 0 < v) (hw : rad w = 1) :
    bearing h (put h u v w) = w := by
  rw [bearing, dir]
  change h.sign • (ρ (put h u v w))⁻¹ • _ = _
  rw [ρ_put hv.le hw, put, sp_tx, smul_smul, smul_smul]
  rw [show h.sign * v⁻¹ * (h.sign * v) = 1 by
        rarith [inv_mul_cancel₀ hv.ne' * h.sign ^ 2, sign_sq h], one_smul]

lemma deriv_put_s (h : Half) (u v : ℝ) (w : V 3) :
    HasDerivAt (fun t => put h t v w) e₀ u :=
  ((hasDerivAt_id' u).add_const _).tx (hasDerivAt_const _ _)

lemma deriv_put_ρ (h : Half) (u v : ℝ) (w : V 3) :
    HasDerivAt (fun t => put h u t w) (h.sign • tx 1 w) v := by
  rw [← tx_smul]
  have hv := (hasDerivAt_id' v).const_mul h.sign
  rw [mul_one] at *
  exact (hv.const_add u).tx (hv.smul_const w)

/-! ## Comparisons -/

lemma soft_nonneg (r x : ℝ) : 0 ≤ soft r x := Real.sqrt_nonneg _

lemma soft_sq (r x : ℝ) : soft r x ^ 2 = r^2 + x^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma left_le_soft (r x : ℝ) : |r| ≤ soft r x :=
  le_of_sq_le_sq (by rarith [soft_sq r x, sq_abs r, sq_nonneg x]) (soft_nonneg ..)

lemma right_le_soft (r x : ℝ) : |x| ≤ soft r x :=
  le_of_sq_le_sq (by rarith [soft_sq r x, sq_abs x, sq_nonneg r]) (soft_nonneg ..)

lemma soft_le (r x : ℝ) : soft r x ≤ |r| + |x| :=
  le_of_sq_le_sq
    (by rarith [soft_sq r x, sq_abs x, sq_abs r, abs_nonneg x * abs_nonneg r])
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

lemma soft_mono (r : ℝ) {x y : ℝ} (h : |x| ≤ |y|) :
    soft r x ≤ soft r y :=
  Real.sqrt_le_sqrt (by rarith [sq_le_sq.mpr h])

lemma R_nonneg (r : ℝ) (z : V 4) : 0 ≤ R r z := soft_nonneg _ _

lemma R_sq (r : ℝ) (z : V 4) : R r z ^ 2 = r^2 + rad z ^ 2 := soft_sq _ _

lemma r_le_R (r : ℝ) (z : V 4) : |r| ≤ R r z := left_le_soft _ _

lemma R_pos (hr : 0 < r) (z : V 4) : 0 < R r z :=
  (abs_pos.mpr hr.ne').trans_le (r_le_R r z)

lemma rad_le_R (r : ℝ) (z : V 4) : rad z ≤ R r z :=
  (le_abs_self _).trans (right_le_soft _ _)

lemma R_le (r : ℝ) (z : V 4) : R r z ≤ |r| + rad z := by
  simpa only [R, abs_of_nonneg (rad_nonneg z)] using soft_le r (rad z)

lemma norm_le_R (r : ℝ) (z : V 4) : ‖z‖ ≤ R r z :=
  (norm_le_rad z).trans (rad_le_R r z)

lemma rad_sq' (z : V 4) : rad z ^ 2 = (z 0)^2 + ρ z ^ 2 := by
  have e := tx_dot (z 0) (z 0) (sp z) (sp z)
  rw [tx_sp, ← rad_sq, ← rad_sq, ← sq] at e
  exact e

lemma rad_le' (z : V 4) : rad z ≤ |z 0| + ρ z :=
  le_of_sq_le_sq (by rarith [rad_sq' z, sq_abs (z 0), abs_nonneg (z 0) * ρ_nonneg z])
    (add_nonneg (abs_nonneg _) (ρ_nonneg _))

lemma ρ_le_rad (z : V 4) : ρ z ≤ rad z :=
  le_of_sq_le_sq (by rarith [rad_sq' z, sq_nonneg (z 0)]) (rad_nonneg _)

lemma time_le_rad (z : V 4) : |z 0| ≤ rad z :=
  le_of_sq_le_sq (by rarith [rad_sq' z, sq_nonneg (ρ z), sq_abs (z 0)]) (rad_nonneg _)

lemma s_le_rad (h : Half) (z : V 4) : |s h z| ≤ 2 * rad z := by
  apply (abs_sub _ _).trans
  rw [abs_mul, sign_abs, abs_of_nonneg (ρ_nonneg _)]
  rarith [time_le_rad z, ρ_le_rad z]

lemma ρ_le_R (r : ℝ) (z : V 4) : ρ z ≤ R r z :=
  (ρ_le_rad z).trans (rad_le_R _ _)

lemma Q_le (z : V 4) : |Q z| ≤ rad z ^ 2 := by
  rw [Q, rad_sq', abs_le]
  constructor
  · rarith [sq_nonneg (z 0)]
  · rarith [sq_nonneg (ρ z)]

lemma d_nonneg (r : ℝ) (z : V 4) : 0 ≤ d r z := soft_nonneg _ _

lemma r_le_d (r : ℝ) (z : V 4) : |r| ≤ d r z := left_le_soft _ _

lemma d_pos (hr : 0 < r) (z : V 4) : 0 < d r z :=
  (abs_pos.mpr hr.ne').trans_le (r_le_d r z)

lemma d_le (hr : 0 < r) (z : V 4) : d r z ≤ |r| + |Q z| / R r z := by
  have h := soft_le r (Q z / R r z)
  rw [abs_div, abs_of_pos (R_pos hr z)] at h
  exact h

lemma Q_le_d (hr : 0 < r) (z : V 4) : |Q z| ≤ d r z * R r z := by
  have h := right_le_soft r (Q z / R r z)
  rw [abs_div, abs_of_pos (R_pos hr z)] at h
  exact (div_le_iff₀ (R_pos hr z)).mp h

lemma d_le_R (hr : 0 < r) (z : V 4) : d r z ≤ R r z := by
  apply soft_mono
  rw [abs_div, abs_of_pos (R_pos hr z), abs_of_nonneg (rad_nonneg z),
    div_le_iff₀ (R_pos hr z)]
  rarith [Q_le z, rad_le_R r z * rad_nonneg z]

lemma d_le_s (hr : 0 < r) (h : Half) (z : V 4) :
    d r z ≤ 3 * soft r (s h z) := by
  have m : |Q z| / R r z ≤ 2 * |s h z| := by
    rw [div_le_iff₀ (R_pos hr z), ← s_mul_op h, abs_mul]
    rarith [s_le_rad h.op z * abs_nonneg (s h z), rad_le_R r z * abs_nonneg (s h z)]
  rarith [d_le hr z, m, left_le_soft r (s h z), right_le_soft r (s h z)]

lemma s_op_abs (ht : 0 ≤ h.sign * z 0) : |s h.op z| = |z 0| + ρ z := by
  rw [s_op]
  cases h
  · rw [Half.sign_past] at *
    rw [abs_of_nonpos (by rarith [ht, ρ_nonneg z]), abs_of_nonpos (by rarith [ht])]
    rarith
  · rw [Half.sign_future] at *
    rw [abs_of_nonneg (by rarith [ht, ρ_nonneg z]), abs_of_nonneg (by rarith [ht])]
    rarith

lemma s_le_d (hr : 0 < r) (ht : 0 ≤ h.sign * z 0) :
    |s h z| ≤ 3 * d r z := by
  have hQ := Q_le_d hr z
  rw [← s_mul_op h, abs_mul, s_op_abs ht] at hQ
  apply le_of_mul_le_mul_right _ (R_pos hr z)
  rarith [hQ, rad_le' z * abs_nonneg (s h z), R_le r z * abs_nonneg (s h z),
    s_le_rad h z * abs_nonneg r, rad_le_R r z * abs_nonneg r, r_le_d r z * R_nonneg r z]

lemma soft_s_le_d (hr : 0 < r) (ht : 0 ≤ h.sign * z 0) :
    soft r (s h z) ≤ 4 * d r z := by
  rarith [soft_le r (s h z), r_le_d r z, s_le_d hr ht]

lemma time_le_s (h : Half) (z : V 4) : |z 0| ≤ |s h z| + ρ z := by
  have H := abs_add_le (s h z) (h.sign * ρ z)
  rw [abs_mul, sign_abs, abs_of_nonneg (ρ_nonneg _), one_mul, s, sub_add_cancel] at H
  exact H

lemma R_le_s (h : Half) (r : ℝ) (z : V 4) :
    R r z ≤ 2 * soft r (s h z) + 2 * ρ z := by
  rarith [R_le r z, rad_le' z, time_le_s h z,
    left_le_soft r (s h z), right_le_soft r (s h z)]

lemma exists_half (z : V 4) : ∃ h : Half, 0 ≤ h.sign * z 0 := by
  rcases le_total 0 (z 0) with ht | ht
  · exact ⟨.future, by rwa [Half.sign_future, one_mul]⟩
  · exact ⟨.past, by rw [Half.sign_past]; rarith [ht]⟩

lemma off_cone (hr : 0 < r) (hoff : ∀ h, ¬OnCone h r z) :
    R r z ≤ 136 * d r z := by
  obtain ⟨h, ht⟩ := exists_half z
  unfold OnCone at hoff
  rarith [hoff h, R_le_s h r z, soft_s_le_d hr ht]

lemma time_half (hs : |s h z| < ρ z) : 0 < h.sign * z 0 := by
  rw [s, abs_lt] at hs
  cases h <;> simp only [Half.sign] at * <;> rarith [hs]

lemma time_unique {k : Half} (hh : 0 < h.sign * z 0) (hk : 0 ≤ k.sign * z 0) : h = k := by
  cases h <;> cases k <;> try rfl
  all_goals exfalso; simp only [Half.sign] at *; rarith [hh, hk]

namespace OnCone

lemma pos (hc : OnCone h r z) : 0 < ρ z := by
  unfold OnCone at hc
  rarith [hc, soft_nonneg r (s h z)]

lemma unit (hc : OnCone h r z) : rad (bearing h z) = 1 := rad_bearing h hc.pos

lemma narrow (hc : OnCone h r z) : 16 * |s h z| < ρ z := by
  unfold OnCone at hc
  rarith [hc, right_le_soft r (s h z)]

lemma time (hc : OnCone h r z) : 0 < h.sign * z 0 :=
  time_half (by rarith [hc.narrow, hc.pos])

lemma time_bound (hc : OnCone h r z) : |z 0| < 2 * ρ z := by
  rarith [time_le_s h z, hc.narrow, hc.pos]

lemma unique {k : Half} (hh : OnCone h r z) (hk : OnCone k r z) : h = k :=
  time_unique hh.time hk.time.le

lemma radial (hc : OnCone h r z) : R r z ≤ 3 * ρ z := by
  unfold OnCone at hc
  rarith [hc, R_le_s h r z, ρ_nonneg z]

lemma opposite (hc : OnCone h r z) : R r z ≤ 3 * |s h.op z| := by
  rw [s_op_abs hc.time.le]
  rarith [hc.radial, abs_nonneg (z 0)]

lemma thin (hc : OnCone h r z) (hr : 0 < r) : |s h z| ≤ 3 * d r z :=
  s_le_d hr hc.time.le

end OnCone

lemma soft_sub_le (r x y : ℝ) : soft r x - soft r y ≤ |x - y| := by
  rw [sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (add_nonneg (abs_nonneg _) (soft_nonneg ..))
  have hx := le_abs_self ((x - y) * y)
  rw [abs_mul] at hx
  rarith [soft_sq r x, soft_sq r y, hx, sq_abs (x - y),
    abs_nonneg (x - y) * right_le_soft r y]

lemma abs_soft_sub_le (r x y : ℝ) : |soft r x - soft r y| ≤ |x - y| := by
  rw [abs_le]
  exact ⟨by rarith [soft_sub_le r y x, abs_sub_comm x y], soft_sub_le ..⟩

lemma R_sub_le (r : ℝ) (z y : V 4) : |R r z - R r y| ≤ rad (z - y) :=
  (abs_soft_sub_le r (rad z) (rad y)).trans (abs_rad_sub_rad_le ..)

lemma age_diff (h : Half) (r : ℝ) (z : V 4) :
    |R r z / √2 - ρ z| ≤ |r| + |s h z| := by
  have rad_eq : rad z = soft (ρ z) (z 0) :=
    (sq_eq_sq₀ (rad_nonneg _) (soft_nonneg ..)).mp (by
      rarith [rad_sq' z, soft_sq (ρ z) (z 0)])
  have null : soft (ρ z) (h.sign * ρ z) = √2 * ρ z :=
    (sq_eq_sq₀ (soft_nonneg ..) (mul_nonneg (Real.sqrt_nonneg _) (ρ_nonneg _))).mp (by
      rarith [soft_sq (ρ z) (h.sign * ρ z), sign_sq h * ρ z ^ 2,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2) * ρ z ^ 2])
  have bd : |rad z - √2 * ρ z| ≤ |s h z| := by
    rw [rad_eq, ← null]
    exact abs_soft_sub_le ..
  have sq : 1 ≤ √(2 : ℝ) := Real.one_le_sqrt.mpr (by norm_num)
  have pos : 0 < √(2 : ℝ) := by rarith [sq]
  rw [div_sub' pos.ne', abs_div, abs_of_pos pos]
  apply div_le_self (abs_nonneg _) sq |>.trans
  rw [abs_le] at bd ⊢
  constructor
  · rarith [bd, rad_le_R r z, abs_nonneg r]
  · rarith [bd, R_le r z]

lemma one_le_tail (r : ℝ) (z : V 4) : 1 ≤ tail r z :=
  Real.one_le_exp (div_nonneg (R_nonneg ..) (Real.sqrt_nonneg _))

lemma tail_pos (r : ℝ) (z : V 4) : 0 < tail r z := Real.exp_pos _

/-! ## Dilations and rotations -/

lemma soft_mul (a r x : ℝ) : soft (a * r) (a * x) = |a| * soft r x :=
  (sq_eq_sq₀ (soft_nonneg ..) (mul_nonneg (abs_nonneg _) (soft_nonneg ..))).mp (by
    rw [soft_sq, mul_pow |a|, sq_abs, soft_sq]
    rarith)

lemma ρ_smul (a : ℝ) (z : V 4) : ρ (a • z) = |a| * ρ z := by
  rw [ρ, sp_smul, rad_smul, ρ]

lemma s_smul (ha : 0 < a) (h : Half) (z : V 4) :
    s h (a • z) = a * s h z := by
  rw [s, s, ρ_smul, abs_of_pos ha, Pi.smul_apply, smul_eq_mul]
  rarith

lemma bearing_smul (ha : 0 < a) (h : Half) (z : V 4) :
    bearing h (a • z) = bearing h z := by
  rw [bearing, sp_smul, dir_smul ha, bearing]

lemma Q_smul (a : ℝ) (z : V 4) : Q (a • z) = a^2 * Q z := by
  rw [Q, Q, ρ_smul, mul_pow, sq_abs, Pi.smul_apply, smul_eq_mul]
  rarith

lemma R_smul (ha : 0 < a) (r : ℝ) (z : V 4) :
    R (a*r) (a • z) = a * R r z := by
  rw [R, R, rad_smul, abs_of_pos ha, soft_mul, abs_of_pos ha]

lemma d_smul (ha : 0 < a) (r : ℝ) (z : V 4) :
    d (a*r) (a • z) = a * d r z := by
  rw [d, d, Q_smul, R_smul ha, sq, mul_assoc, mul_div_mul_left _ _ ha.ne',
    mul_div_assoc, soft_mul, abs_of_pos ha]

lemma onCone_smul (ha : 0 < a) :
    OnCone h (a*r) (a • z) ↔ OnCone h r z := by
  rw [OnCone, OnCone, ρ_smul, s_smul ha, soft_mul, abs_of_pos ha, mul_left_comm,
    mul_lt_mul_iff_right₀ ha]

lemma turn_rad (w : V 3) : rad (turn *ᵥ w) = rad w := by
  rw [rad, turn_dot, rad]

lemma turn4_rad (z : V 4) : rad (turn4 *ᵥ z) = rad z := by
  rw [rad, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, turn4_orth, vecMul_one, rad]

lemma ρ_turn (z : V 4) : ρ (turn4 *ᵥ z) = ρ z := by
  rw [ρ, turn4_apply, sp_tx, turn_rad, ρ]

lemma s_turn (h : Half) (z : V 4) : s h (turn4 *ᵥ z) = s h z := by
  rw [s, ρ_turn, turn4_apply, tx_zero, s]

lemma bearing_turn (h : Half) (z : V 4) :
    bearing h (turn4 *ᵥ z) = turn *ᵥ bearing h z := by
  rw [bearing, bearing, dir, dir, turn4_apply, sp_tx, turn_rad, mulVec_smul, mulVec_smul]

lemma Q_turn (z : V 4) : Q (turn4 *ᵥ z) = Q z := by
  rw [Q, ρ_turn, turn4_apply, tx_zero, Q]

lemma R_turn (r : ℝ) (z : V 4) : R r (turn4 *ᵥ z) = R r z := by
  rw [R, turn4_rad, R]

lemma d_turn (r : ℝ) (z : V 4) : d r (turn4 *ᵥ z) = d r z := by
  rw [d, Q_turn, R_turn, d]

lemma onCone_turn : OnCone h r (turn4 *ᵥ z) ↔ OnCone h r z := by
  rw [OnCone, s_turn, ρ_turn, OnCone]

lemma turn_axis_dist (w : V 3) :
    rad ((turn *ᵥ w) - axis) = rad (w - axis) := by
  rw [← turn_rad (w - axis), mulVec_sub, show turn *ᵥ axis = axis from turn_axis]

/-! ## Differential properties -/

variable {n : ℕ∞ω}

lemma continuous_ρ : Continuous ρ := continuous_rad.comp continuous_sp

lemma continuous_s (h : Half) : Continuous (s h) :=
  (continuous_apply _).sub (continuous_const.mul continuous_ρ)

lemma continuous_soft (r : ℝ) : Continuous (soft r) :=
  (continuous_const.add (continuous_id.pow 2)).sqrt

lemma isOpen_onCone (h : Half) (r : ℝ) : IsOpen {z | OnCone h r z} :=
  isOpen_lt (continuous_const.mul ((continuous_soft r).comp (continuous_s h))) continuous_ρ

lemma OnCone.eventually (hc : OnCone h r z) : ∀ᶠ y in 𝓝 z, OnCone h r y :=
  (isOpen_onCone h r).mem_nhds hc

lemma smooth_ρ (hz : 0 < ρ z) : ContDiffAt ℝ n ρ z :=
  (contDiffAt_rad (ρ_pos.mp hz)).comp z contDiff_sp.contDiffAt

lemma smooth_s (h : Half) (hz : 0 < ρ z) : ContDiffAt ℝ n (s h) z :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.sub (contDiffAt_const.mul (smooth_ρ hz))

lemma smooth_bearing (h : Half) (hz : 0 < ρ z) :
    ContDiffAt ℝ n (bearing h) z :=
  (contDiffAt_const (c := h.sign)).smul ((contDiffAt_dir (ρ_pos.mp hz)).comp z contDiff_sp.contDiffAt)

lemma continuousAt_bearing (h : Half) (hz : 0 < ρ z) :
    ContinuousAt (bearing h) z :=
  (smooth_bearing (n := 1) h hz).continuousAt

lemma smooth_Q : ContDiff ℝ n Q :=
  ((contDiff_apply ℝ ℝ 0).pow 2).sub (contDiff_sq_rad.comp contDiff_sp)

lemma smooth_soft (hr : 0 < r) : ContDiff ℝ n (soft r) :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ =>
    (add_pos_of_pos_of_nonneg (pow_pos hr _) (sq_nonneg _)).ne'

lemma smooth_R (hr : 0 < r) : ContDiff ℝ n (R r) :=
  (contDiff_const.add contDiff_sq_rad).sqrt fun _ =>
    (add_pos_of_pos_of_nonneg (pow_pos hr _) (sq_nonneg _)).ne'

lemma smooth_d (hr : 0 < r) : ContDiff ℝ n (d r) :=
  (smooth_soft hr).comp (smooth_Q.div (smooth_R hr) fun z => (R_pos hr z).ne')

lemma smooth_tail (hr : 0 < r) : ContDiff ℝ n (tail r) :=
  ((smooth_R hr).div_const (√2)).exp

lemma fderiv_ρ (hz : 0 < ρ z) (v : V 4) :
    fderiv ℝ ρ z v = dir (sp z) ⬝ᵥ sp v := by
  change fderiv ℝ (rad ∘ spCLM 3) z v = _
  have nne : spCLM 3 z ≠ 0 := ρ_pos.mp hz
  rw [fderiv_comp z (differentiableAt_rad nne) (spCLM 3).differentiableAt,
    ContinuousLinearMap.comp_apply, (spCLM 3).fderiv, fderiv_rad nne]
  rfl

lemma fderiv_s (h : Half) (hz : 0 < ρ z) (v : V 4) :
    fderiv ℝ (s h) z v = tx 1 (-bearing h z) ⬝ᵥ v := by
  let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have diff := (smooth_ρ (n := 1) hz).differentiableAt one_ne_zero
  change fderiv ℝ (fun y => t y - h.sign * ρ y) z v = _
  rw [fderiv_fun_sub t.differentiableAt (diff.const_mul h.sign),
    t.fderiv, fderiv_const_mul diff, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul, fderiv_ρ hz]
  have eq := tx_dot 1 (v 0) (-bearing h z) (sp v)
  rw [tx_sp] at eq
  rw [eq, one_mul, neg_dotProduct, bearing, smul_dotProduct, smul_eq_mul, ← sub_eq_add_neg]
  rfl

/-! ## Rectangular ray tube

Used to construct pulses before cutting off. Near-cone points can move inward
in either ray depth or thin coordinate.
-/

structure Tube where
  core : ℝ
  width : ℝ
  depth : Half → ℝ
  sector : Half → Set (V 3)
deriving Inhabited

namespace Tube

structure Good (T : Tube) : Prop where
  core : 0 < T.core
  width : 0 < T.width
  depth : ∀ h, 0 < T.depth h
  sector : ∀ h, IsOpen (T.sector h)

def center (T : Tube) : Set (V 4) :=
  {z | |z 0| < 2 * T.core ∧ ρ z < T.core}

def side (T : Tube) (h : Half) : Set (V 4) :=
  {z | 8 * |s h z| < ρ z ∧ |s h z| < T.width ∧
    ρ z < T.depth h ∧ bearing h z ∈ T.sector h}

def region (T : Tube) : Set (V 4) :=
  {z | z ∈ T.center ∨ ∃ h, z ∈ T.side h}

variable {T : Tube}

lemma center_subset (T : Tube) : T.center ⊆ T.region := fun _ => Or.inl

lemma side_subset (T : Tube) (h : Half) : T.side h ⊆ T.region :=
  fun _ hz => Or.inr ⟨h, hz⟩

lemma side_pos (hz : z ∈ T.side h) : 0 < ρ z := by
  rarith [hz.1, abs_nonneg (s h z)]

lemma side_time (hz : z ∈ T.side h) : 0 < h.sign * z 0 :=
  time_half (by rarith [hz.1, side_pos hz])

lemma rad_center (hz : z ∈ T.center) : rad z < 3 * T.core := by
  rarith [hz.1, hz.2, rad_le' z]

lemma center_of_rad (hz : rad z < T.core) : z ∈ T.center :=
  ⟨by rarith [hz, rad_nonneg z, time_le_rad z], (ρ_le_rad z).trans_lt hz⟩

lemma rad_side (hz : z ∈ T.side h) : rad z < 3 * T.depth h := by
  rarith [hz.1, hz.2.2.1, side_pos hz, rad_le' z, time_le_s h z]

lemma bounded (T : Tube) : Bornology.IsBounded T.region := by
  let d₀ := max (max T.core (T.depth .past)) (T.depth .future)
  apply (isCompact_rad_le (n := 4) (3*d₀)).isBounded.subset
  intro z hz
  change rad z ≤ 3*d₀
  rcases hz with hz | ⟨h, hz⟩
  · have le : T.core ≤ d₀ := (le_max_left ..).trans (le_max_left ..)
    rarith [le, rad_center hz]
  · have le : T.depth h ≤ d₀ := by
      cases h
      · exact (le_max_right ..).trans (le_max_left ..)
      · exact le_max_right ..
    rarith [le, rad_side hz]

lemma Good.zero (hT : T.Good) : 0 ∈ T.region :=
  T.center_subset (center_of_rad (by simpa only [rad_zero] using hT.core))

lemma open_center (T : Tube) : IsOpen T.center :=
  (isOpen_lt (continuous_apply _).abs continuous_const).inter
    (isOpen_lt continuous_ρ continuous_const)

lemma Good.open_side (hT : T.Good) (h : Half) : IsOpen (T.side h) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have b := (continuousAt_bearing h (side_pos hz)) ((hT.sector h).mem_nhds hz.2.2.2)
  have n : ∀ᶠ y in 𝓝 z, 8 * |s h y| < ρ y :=
    (isOpen_lt (continuous_const.mul (continuous_s h).abs) continuous_ρ).mem_nhds hz.1
  have u : ∀ᶠ y in 𝓝 z, |s h y| < T.width :=
    (isOpen_lt (continuous_s h).abs continuous_const).mem_nhds hz.2.1
  have v : ∀ᶠ y in 𝓝 z, ρ y < T.depth h :=
    (isOpen_lt continuous_ρ continuous_const).mem_nhds hz.2.2.1
  exact n.and (u.and (v.and b))

lemma Good.isOpen (hT : T.Good) : IsOpen T.region := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  rcases hz with hz | ⟨h,hz⟩
  · exact mem_of_superset (T.open_center.mem_nhds hz) T.center_subset
  · exact mem_of_superset ((hT.open_side h).mem_nhds hz) (T.side_subset h)

lemma onCone_iff (hc : OnCone h r z) :
    z ∈ T.region ↔
      ρ z < T.core ∨ |s h z| < T.width ∧ ρ z < T.depth h ∧ bearing h z ∈ T.sector h := by
  constructor
  · rintro (hz | ⟨k,hz⟩)
    · exact Or.inl hz.2
    · obtain rfl := time_unique hc.time (side_time hz).le
      exact Or.inr hz.2
  · rintro (hz|hz)
    · exact T.center_subset ⟨by rarith [hc.time_bound, hz], hz⟩
    · exact T.side_subset h ⟨by rarith [hc.narrow, hc.pos], hz⟩

end Tube

/-- Down-set property on each cone of fixed bearing. -/
def Rectangular (r : ℝ) (Ω : Set (V 4)) : Prop :=
  ∀ {h z y}, z ∈ Ω → OnCone h r z → OnCone h r y →
    ρ y ≤ ρ z → |s h y| ≤ |s h z| → bearing h y = bearing h z → y ∈ Ω

lemma rectangular_univ (r : ℝ) : Rectangular r univ :=
  fun _ _ _ _ _ _ => mem_univ _

lemma Tube.rectangular (T : Tube) (r : ℝ) : Rectangular r T.region := by
  intro h z y hz cz cy v u b
  rw [Tube.onCone_iff cz] at hz
  rw [Tube.onCone_iff cy, b]
  rcases hz with hz|⟨u',v',b'⟩
  · exact Or.inl (v.trans_lt hz)
  · exact Or.inr ⟨u.trans_lt u', v.trans_lt v', b'⟩

variable {Ω : Set (V 4)}

lemma Rectangular.step (rect : Rectangular r Ω)
    (hz : z ∈ Ω) (cz : OnCone h r z)
    (hu : |u| ≤ |s h z|) (hv : v ≤ ρ z) (hi : 16 * soft r u < v) :
    put h u v (bearing h z) ∈ Ω ∧ OnCone h r (put h u v (bearing h z)) := by
  have pos : 0 < v := by rarith [hi, soft_nonneg r u]
  have cy : OnCone h r (put h u v (bearing h z)) := by
    rwa [OnCone, ρ_put pos.le cz.unit, s_put pos.le cz.unit]
  exact ⟨rect hz cz cy (by rwa [ρ_put pos.le cz.unit])
    (by rwa [s_put pos.le cz.unit]) (bearing_put pos cz.unit), cy⟩

def setS (h : Half) (z : V 4) (u : ℝ) : V 4 :=
  tx (u + h.sign * ρ z) (sp z)

lemma setS_eq (h : Half) (z : V 4) (u : ℝ) :
    setS h z u = put h u (ρ z) (bearing h z) := by
  rw [setS, put]
  have H := congrArg sp (put_s h z)
  rw [put, sp_tx] at H
  rw [H]

lemma setS_self (h : Half) (z : V 4) : setS h z (s h z) = z := by
  rw [setS_eq, put_s]

lemma ρ_setS (h : Half) (z : V 4) (u : ℝ) : ρ (setS h z u) = ρ z := by
  rw [ρ, setS, sp_tx, ρ]

lemma bearing_setS (h : Half) (z : V 4) (u : ℝ) :
    bearing h (setS h z u) = bearing h z := by
  rw [bearing, setS, sp_tx, bearing]

lemma s_setS (h : Half) (z : V 4) (u : ℝ) : s h (setS h z u) = u := by
  rw [s, ρ_setS, setS, tx_zero, add_sub_cancel_right]

lemma setS_setS (h : Half) (z : V 4) (u v : ℝ) :
    setS h (setS h z u) v = setS h z v := by
  rw [setS_eq, ρ_setS, bearing_setS, setS_eq]

lemma deriv_setS (h : Half) (z : V 4) (u : ℝ) : HasDerivAt (setS h z) e₀ u :=
  ((hasDerivAt_id' u).add_const _).tx (hasDerivAt_const _ _)

lemma OnCone.setS_mem (cz : OnCone h r z) (hu : |u| ≤ |s h z|) :
    OnCone h r (setS h z u) := by
  rw [OnCone, s_setS, ρ_setS]
  unfold OnCone at cz
  rarith [cz, soft_mono r hu]

lemma Rectangular.vertical (rect : Rectangular r Ω)
    (hz : z ∈ Ω) (cz : OnCone h r z) (hu : |u| ≤ |s h z|) :
    setS h z u ∈ Ω :=
  rect hz cz (cz.setS_mem hu) (ρ_setS ..).le (by rwa [s_setS]) (bearing_setS ..)

/-! ## Viewing charts

An `Eye` views a field near a point, with a chosen scale and coordinates for
taking derivatives. `disk` is uniform Cartesian scaling. `lens` is tailored for
conormal estimates: scale R, but d in the thin direction on each cone, with
an optional additional transverse scaling helpful on the axis.

`shade σ` scales spatial components perpendicular to axis by σ.
-/

def tran (x : V 3) : V 3 := x - x 0 • axis

def shade (σ : ℝ) (x : V 3) : V 3 := x 0 • axis + σ • tran x

lemma tran_axis : tran axis = 0 := by
  rw [tran, axis, Pi.single_eq_same, one_smul, sub_self]

lemma tran_sub (x y : V 3) : tran (x - y) = tran x - tran y := by
  rw [tran, Pi.sub_apply, sub_smul, tran, tran]; abel

lemma tran_smul (a : ℝ) (x : V 3) : tran (a • x) = a • tran x := by
  rw [tran, Pi.smul_apply, smul_eq_mul, tran, smul_sub, smul_smul]

lemma tran_zero : tran 0 = 0 := by
  simp only [tran, Pi.zero_apply, zero_smul, sub_self]

lemma tran_fst (x : V 3) : tran x 0 = 0 := by
  rw [tran, Pi.sub_apply, Pi.smul_apply, axis, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self]

lemma shade_zero (σ : ℝ) : shade σ 0 = 0 := by
  rw [shade, tran_zero, smul_zero, add_zero, Pi.zero_apply, zero_smul]

lemma shade_one (x : V 3) : shade 1 x = x := by
  rw [shade, one_smul, tran]; abel

lemma shade_fst (σ : ℝ) (x : V 3) : shade σ x 0 = x 0 := by
  rw [shade, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, tran_fst,
    axis, Pi.single_eq_same, smul_zero, smul_eq_mul, mul_one, add_zero]

lemma tran_shade (σ : ℝ) (x : V 3) : tran (shade σ x) = σ • tran x := by
  rw [tran, shade_fst, shade]; abel

lemma shade_shade (σ τ : ℝ) (x : V 3) : shade σ (shade τ x) = shade (σ*τ) x := by
  rw [shade, shade_fst, tran_shade, smul_smul, shade]

lemma continuous_shade (σ : ℝ) : Continuous (shade σ) :=
  ((continuous_apply _).smul continuous_const).add
    ((continuous_const (y := σ)).smul
      (continuous_id.sub ((continuous_apply 0).smul (continuous_const (y := axis)))))

structure Eye where
  z : V 4
  go : V 4 → V 4
  center : go 0 = z
  cts : Continuous go

lemma Eye.tendsto (e : Eye) : Tendsto e.go (𝓝 0) (𝓝 e.z) := by
  rw [← e.center]
  exact e.cts.continuousAt

def disk (a : ℝ) (z : V 4) : Eye where
  z := z
  go y := z + a • y
  center := by simp only [smul_zero, add_zero]
  cts := continuous_const.add ((continuous_const (y := a)).smul continuous_id)

open Classical in
def tilt (r : ℝ) (z : V 4) : ℝ :=
  if OnCone .future r z then 1
  else if OnCone .past r z then -1
  else 0

/-- Thin coordinate for the lens centered at z. -/
def tick (r : ℝ) (z : V 4) (y : V 4) : ℝ :=
  y 0 - tilt r z * ρ y

lemma tilt_cone (hc : OnCone h r z) : tilt r z = h.sign := by
  unfold tilt
  split_ifs with hf hp
  · rw [hc.unique hf]; rfl
  · rw [hc.unique hp]; rfl
  · cases h <;> contradiction

lemma tick_cone (hc : OnCone h r z) (y : V 4) : tick r z y = s h y := by
  rw [tick, tilt_cone hc, s]

lemma tick_off (hoff : ∀ h, ¬OnCone h r z) (y : V 4) : tick r z y = y 0 := by
  rw [tick, tilt, ite_eq_right (hoff _), ite_eq_right (hoff _), zero_mul, sub_zero]

lemma tick_ext {x y : V 4} (ht : tick r z x = tick r z y)
    (hs : sp x = sp y) : x = y := by
  rw [tick, tick, ρ, ρ, hs] at ht
  have h0 : x 0 = y 0 := by rarith [ht]
  exact (tx_sp x).symm.trans ((congr (congrArg tx h0) hs).trans (tx_sp y))

def lens (r σ : ℝ) (z : V 4) : Eye where
  z := z
  go y :=
    let x := sp z + R r z • shade σ (sp y)
    tx (tick r z z + d r z * y 0 + tilt r z * rad x) x
  center := by
    simp only [sp_zero, shade_zero, smul_zero, add_zero, Pi.zero_apply, mul_zero,
      tick, ρ, sub_add_cancel, tx_sp]
  cts := by
    have xs : Continuous (fun y => sp z + R r z • shade σ (sp y)) :=
      continuous_const.add ((continuous_const (y := R r z)).smul
        ((continuous_shade σ).comp continuous_sp))
    exact ((continuous_const.add (continuous_const.mul (continuous_apply 0))).add
      (continuous_const.mul (continuous_rad.comp xs))).tx xs

lemma sp_lens (r σ : ℝ) (z y : V 4) :
    sp ((lens r σ z).go y) = sp z + R r z • shade σ (sp y) := sp_tx ..

lemma tick_lens (r σ : ℝ) (z y : V 4) :
    tick r z ((lens r σ z).go y) = tick r z z + d r z * y 0 := by
  rw [tick, ρ, sp_lens]
  simp only [lens, tx_zero, add_sub_cancel_right]

lemma shade_smul (σ a : ℝ) (x : V 3) : shade σ (a • x) = a • shade σ x := by
  rw [shade, shade, tran_smul, Pi.smul_apply, smul_eq_mul, smul_add,
    smul_smul, smul_smul, smul_smul, mul_comm σ a]

def unzoom (r σ : ℝ) (z y : V 4) : V 4 :=
  tx ((tick r z y - tick r z z) / d r z)
    ((R r z)⁻¹ • shade σ⁻¹ (sp y - sp z))

lemma unzoom_self (r σ : ℝ) (z : V 4) : unzoom r σ z z = 0 := by
  rw [unzoom, sub_self, sub_self, shade_zero, smul_zero, zero_div, tx_zero_zero]

lemma lens_unzoom {σ : ℝ} (hr : 0 < r) (hp : 0 < σ) (z y : V 4) :
    (lens r σ z).go (unzoom r σ z y) = y := by
  apply tick_ext (r := r) (z := z)
  · rw [tick_lens, unzoom, tx_zero, mul_div_cancel₀ _ (d_pos hr z).ne']
    rarith
  · rw [sp_lens, unzoom, sp_tx, shade_smul, shade_shade, mul_inv_cancel₀ hp.ne',
      shade_one, smul_smul, mul_inv_cancel₀ (R_pos hr z).ne', one_smul]
    abel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

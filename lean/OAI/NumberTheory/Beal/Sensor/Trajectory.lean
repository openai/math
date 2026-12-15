module

public import OAI.NumberTheory.Beal.Sensor.Regions
public import OAI.NumberTheory.Beal.Sensor.Port

/-!
# Sensor parameters as spacing grows

 Here we give analytic facts for the
profiles of one sensor piece (cf. the `Curve` and `Port` records),
parametrized along a trajectory over `T → ∞`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Sensor

open Filter

/-- Parameters held fixed along a trajectory. -/
structure Trajectory (N : ℕ) where
  B : Band
  h : ℝ
  pos : 0 < h
  off : ℝ
  large : (N : ℝ) ≤ off
  top : Fin (N+1) → ℝ
  last : top (Fin.last N) = 0

namespace Trajectory

variable {N : ℕ} (z : Trajectory N)

/-- Noise curve on one sector piece. -/
def curve (γ : Fin (N+1) → ℝ) (T : ℝ) : Curve N where
  H := z.h*T^2
  Q := z.h*T^2 * z.B.lo
  level j := (z.off - j.val) * (z.h*T) + z.top j
  slope j := rate z.B j.val * (z.h*T) + γ j

/-- Signal parameters (common across pieces). -/
def port (d : ℝ) (σ : Fin N → ℝ) (T : ℝ) : Port N where
  level j := (d - j.val) * (z.h*T)
  slope j := rate z.B j.val * (z.h*T) + σ j

theorem eventually_step {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ T in atTop, b ≤ a * (z.h*T) :=
  ((tendsto_id.const_mul_atTop z.pos).const_mul_atTop ha).eventually
    (eventually_ge_atTop b)

private theorem eventually_nonneg {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ T in atTop, 0 ≤ a * (z.h*T) + b :=
  (z.eventually_step ha (-b)).mono fun _ h => by linarith

private theorem eventually_affine {a a' : ℝ} (ha : a < a') (b b' : ℝ) :
    ∀ᶠ T in atTop, a * (z.h*T) + b ≤ a' * (z.h*T) + b' := by
  filter_upwards [z.eventually_step (sub_pos.mpr ha) (b-b')] with T h
  linarith

private theorem eventually_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∀ᶠ T in atTop, b * (z.h*T) + c ≤ a * (z.h*T^2) := by
  filter_upwards [z.eventually_step one_pos (max c 0),
    (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (b+1))] with T h h'
  change b + 1 ≤ a * T at h'
  rw [one_mul, max_le_iff] at h
  linarith [mul_le_mul_of_nonneg_right h' h.2]

theorem eventually_curve (γ : Fin (N+1) → ℝ) :
    ∀ᶠ T in atTop, (z.curve γ T).Valid := by
  have hl : ∀ᶠ T in atTop, ∀ j, 0 ≤ (z.curve γ T).level j := by
    refine eventually_all.mpr fun j => ?_
    cases j using Fin.lastCases with
    | last =>
      filter_upwards [eventually_ge_atTop 0] with T hT
      simpa only [curve, Fin.val_last, z.last, add_zero] using
        mul_nonneg (sub_nonneg.mpr z.large) (mul_nonneg z.pos.le hT)
    | cast j =>
      have : (j.val : ℝ) < z.off := (Nat.cast_lt.mpr j.isLt).trans_le z.large
      exact z.eventually_nonneg (sub_pos.mpr this) _
  filter_upwards [eventually_gt_atTop 0, hl,
    eventually_all.mpr (fun j => z.eventually_nonneg (rate_pos z.B j.val) (γ j))]
    with T h hl hs
  exact ⟨mul_pos (mul_pos z.pos (pow_pos h _)) z.B.pos, hl, hs⟩

theorem eventually_port {d : ℝ} (hd : z.off ≤ d) (σ : Fin N → ℝ) :
    ∀ᶠ T in atTop, (z.port d σ T).Valid := by
  filter_upwards [eventually_ge_atTop 0,
    eventually_all.mpr (fun j => z.eventually_nonneg (rate_pos z.B j.val) (σ j))]
    with T h hs
  refine ⟨fun j => ?_, hs⟩
  exact mul_nonneg (sub_nonneg.mpr ((Nat.cast_le.mpr j.isLt.le).trans (z.large.trans hd)))
    (mul_nonneg z.pos.le h)

variable (γ : Fin (N+1) → ℝ) (σ : Fin N → ℝ)

theorem curve_line (T : ℝ) (j : Fin (N+1)) (r : ℝ) :
    (z.curve γ T).line j r =
      (z.off + lead z.B j.val r) * (z.h*T) + (z.top j + γ j / r) := by
  simp only [curve, Curve.line, lead]
  ring

theorem port_line (d T : ℝ) (j : Fin N) (r : ℝ) :
    (z.port d σ T).line j r =
      (d + lead z.B j.val r) * (z.h*T) + σ j / r := by
  simp only [port, Port.line, lead]
  ring

theorem line_gap (d T : ℝ) (j : Fin N) (r : ℝ) :
    (z.curve γ T).line j.castSucc r - (z.port d σ T).line j r =
      (z.top j.castSucc + (γ j.castSucc - σ j) / r) - (d - z.off) * (z.h*T) := by
  rw [curve_line, port_line, Fin.val_castSucc]
  ring

theorem full (T r : ℝ) :
    (z.curve γ T).full r = max 0 ((1 - z.B.lo / r) * (z.h*T^2)) := by
  simp only [curve, Curve.full]
  congr 1
  ring

variable {r : ℝ}

theorem full_zero (T : ℝ) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).full r = 0 :=
  (z.full γ T r).trans <| max_eq_left <| mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((one_le_div hr).mpr hb)) (mul_nonneg z.pos.le (sq_nonneg T))

theorem cap_zero {T : ℝ} (hc : (z.curve γ T).Valid) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).cap r = 0 :=
  ((Curve.cap_le_full ..).trans_eq (z.full_zero γ T hr hb)).antisymm (hc.radial_cap.le hr)

theorem eventually_cap {j : Fin (N+1)} (hj : Winner z.B j r) :
    ∀ᶠ T in atTop, (z.curve γ T).cap r = (z.curve γ T).line j r := by
  have hl : ∀ᶠ T in atTop, ∀ k, (z.curve γ T).line j r ≤ (z.curve γ T).line k r := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k = j
    · subst k; exact Eventually.of_forall fun _ => le_rfl
    · simp_rw [curve_line]
      exact z.eventually_affine (add_lt_add_right (hj.lt hk) _) _ _
  have hu : ∀ᶠ T in atTop, (z.curve γ T).line j r ≤ (z.curve γ T).full r := by
    simp_rw [curve_line, full]
    have : 0 < 1 - z.B.lo / r :=
      sub_pos.mpr ((div_lt_one (z.B.pos.trans hj.gt)).mpr hj.gt)
    exact (z.eventually_quadratic this _ _).mono fun _ h => h.trans (le_max_right ..)
  filter_upwards [hl, hu] with T hl hu
  exact le_antisymm (Curve.cap_le_line ..) (le_min hu (Curve.le_lid _ hl))

theorem eventually_other {j : Fin (N+1)} (hj : Winner z.B j r) :
    ∀ᶠ T in atTop, ∀ k : Fin N, k.castSucc ≠ j →
      (z.curve γ T).cap r ≤ (z.port z.off σ T).line k r := by
  refine eventually_all.mpr fun k => eventually_all.mpr fun hk => ?_
  have hl : ∀ᶠ T in atTop, (z.curve γ T).line j r ≤ (z.port z.off σ T).line k r := by
    simp_rw [curve_line, port_line]
    exact z.eventually_affine (add_lt_add_right (hj.lt hk) _) _ _
  exact hl.mono fun _ h => (Curve.cap_le_line ..).trans h

end Trajectory

end OAI.NumberTheory.Beal.Sensor

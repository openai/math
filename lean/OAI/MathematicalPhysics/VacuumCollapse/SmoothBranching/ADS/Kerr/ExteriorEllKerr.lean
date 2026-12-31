module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Unit-mass Kerr (Boyer–Lindquist)

The Cartesian chart is chosen with plain coordinate radius (not oblate).
Time is oriented forward in the exact exterior and already in compact units:
norm tends to −1, not normalized by photon angular velocity.
The sign convention has negative (time, longitude) component for positive spin.

We define the Cartesian metric using the squared forms familiar in BL coordinates:
the azimuthal square uses differential `dz − (a / σ) γ`, which can be realized
by shifting every tangent before evaluating the unit angular metric. Besides
avoiding any coordinate degeneracy at the poles this is convenient for corotation
and future-horizon charts.

See ADS ttorus §2 etc. for its role as reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open Ax
open scoped Matrix Matrix.Norms.Elementwise ContDiff

def rplus (a : ℝ) : ℝ := 1 + √(1 - a ^ 2)
def rminus (a : ℝ) : ℝ := 1 - √(1 - a ^ 2)

def delta (a r : ℝ) : ℝ := r ^ 2 - 2 * r + a ^ 2

/-- Horizon angular velocity. -/
def horizVel (a : ℝ) : ℝ := a / (rplus a ^ 2 + a ^ 2)

/-- Surface gravity. -/
def kappa (a : ℝ) : ℝ := √(1 - a ^ 2) / (rplus a ^ 2 + a ^ 2)

def sigma (a : ℝ) (p : V 4) : ℝ :=
  srad p ^ 2 + a ^ 2 * (p 3 / srad p) ^ 2

/-- Tensor square of a covector. -/
def square (v : V 4) : Mat 4 4 := Matrix.vecMulVec v v

/-- Pullback of unit round metric. -/
def unitAngular (p : V 4) : Mat 4 4 :=
  (srad p ^ 2)⁻¹ • (1 - square dt - square (dr p))

/-- Dual of the axial field in the angular metric. -/
def axialForm (p : V 4) : V 4 :=
  (srad p ^ 2)⁻¹ • axis p

/-- The covector `dt − a cos²(y) dz`. -/
def gamma (a : ℝ) (p : V 4) : V 4 :=
  dt - a • axialForm p

/-- Adjust tangent before evaluating angular part. -/
def adjust (a : ℝ) (p : V 4) : Mat 4 4 :=
  1 - (a / sigma a p) • Matrix.vecMulVec (axis p) (gamma a p)

/-- Kerr metric in Cartesian BL coordinates. -/
def bl (a : ℝ) (p : V 4) : Mat 4 4 :=
  let d := delta a (srad p)
  let s := sigma a p
  (s / d) • square (dr p) -
    (d / s) • square (gamma a p) +
    s • pull (unitAngular p) (adjust a p)

/-! ### Polar formulas for convenient use -/

def sigmaPolar (a r y : ℝ) : ℝ := r ^ 2 + a ^ 2 * Real.sin y ^ 2

/-- Two-by-two symmetric block, rest diagonal. -/
def polarMatrix (tt tz zz rr yy : ℝ) : Mat 4 4 :=
  rows4
    (vec4 tt tz 0 0)
    (vec4 tz zz 0 0)
    (vec4 0 0 rr 0)
    (vec4 0 0 0 yy)

/-- Polar metric. -/
def polarBL (a : ℝ) (q : V 4) : Mat 4 4 :=
  let r := q 2
  let y := q 3
  let c := Real.cos y ^ 2
  let s := sigmaPolar a r y
  let d := delta a r
  polarMatrix
    (-1 + 2 * r / s)
    (-(2 * r / s) * a * c)
    ((r ^ 2 + a ^ 2 + 2 * r / s * a ^ 2 * c) * c)
    (s / d)
    s

/-- Polar cometric (inverse). -/
def polarInvBL (a : ℝ) (q : V 4) : Mat 4 4 :=
  let r := q 2
  let y := q 3
  let c := Real.cos y ^ 2
  let s := sigmaPolar a r y
  let d := delta a r
  polarMatrix
    (-(r ^ 2 + a ^ 2 + 2 * r / s * a ^ 2 * c) / d)
    (-(2 * r / s) * a / d)
    ((1 - 2 * r / s) / (d * c))
    (d / s)
    s⁻¹

/-! ### Elementary horizon algebra -/

variable {a r : ℝ}

lemma one_le_rplus (a : ℝ) : 1 ≤ rplus a :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

lemma rplus_pos (a : ℝ) : 0 < rplus a := zero_lt_one.trans_le (one_le_rplus _)

lemma rplus_le (a : ℝ) : rplus a ≤ 2 := by
  have h := Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg a))
  rw [Real.sqrt_one] at h
  unfold rplus
  rarith [h]

lemma one_sub_sq_pos (ha : |a| < 1) : 0 < 1 - a ^ 2 := by
  have h := abs_lt.mp ha
  rarith [h.1 * h.2]

lemma rminus_lt_rplus (ha : |a| < 1) : rminus a < rplus a := by
  unfold rminus rplus
  rarith [Real.sqrt_pos_of_pos (one_sub_sq_pos ha)]

lemma delta_factor (ha : |a| < 1) (r : ℝ) :
    delta a r = (r - rplus a) * (r - rminus a) := by
  unfold delta rplus rminus
  rarith [Real.sq_sqrt (one_sub_sq_pos ha).le]

lemma delta_rplus (ha : |a| < 1) : delta a (rplus a) = 0 := by
  rw [delta_factor ha, sub_self, zero_mul]

lemma delta_pos (ha : |a| < 1) (hr : rplus a < r) : 0 < delta a r := by
  rw [delta_factor ha]
  exact mul_pos (sub_pos.mpr hr) (sub_pos.mpr ((rminus_lt_rplus ha).trans hr))

lemma sigma_pos (a : ℝ) {p : V 4} (hp : 0 < srad p) :
    0 < sigma a p :=
  add_pos_of_pos_of_nonneg (pow_pos hp _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma sigmaPolar_pos (a : ℝ) (hr : 0 < r) (y : ℝ) :
    0 < sigmaPolar a r y :=
  add_pos_of_pos_of_nonneg (pow_pos hr _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma sigma_polar (a : ℝ) {q : V 4} (hq : q ∈ polarDom) :
    sigma a (polar q) = sigmaPolar a (q 2) (q 3) := by
  rw [sigma, srad_polar hq, polar_eq, vec4_3, mul_div_cancel_left₀ _ hq.1.ne']
  rfl

lemma sigmaPolar_eq (a r y : ℝ) :
    sigmaPolar a r y = r ^ 2 + a ^ 2 - a ^ 2 * Real.cos y ^ 2 := by
  unfold sigmaPolar
  rarith [Real.sin_sq_add_cos_sq y * (a ^ 2)]

lemma kappa_pos (ha : |a| < 1) : 0 < kappa a :=
  div_pos (Real.sqrt_pos_of_pos (one_sub_sq_pos ha))
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (rplus_pos _)) (sq_nonneg _))

@[simp] lemma rplus_zero : rplus 0 = 2 := by norm_num [rplus]
@[simp] lemma rminus_zero : rminus 0 = 0 := by simp [rminus]
@[simp] lemma kappa_zero : kappa 0 = 1 / 4 := by norm_num [kappa]
@[simp] lemma horizVel_zero : horizVel 0 = 0 := zero_div _

/-! ### Interface -/

class BLTheory : Prop where
  toric_bl (a : ℝ) (p : V 4) : ToricAt (bl a) p
  rev_bl (a : ℝ) (p : V 4) : ReversibleAt (bl a) p
  symm_bl (a : ℝ) (p : V 4) : (bl a p).IsSymm
  bl_zero {p : V 4} (hp : 2 < srad p) :
    bl 0 p = eta 4 + (2 / srad p) • square dt + (2 / (srad p - 2)) • square (dr p)

  pullback_bl {a : ℝ} {q : V 4} (ha : |a| < 1) (hq : q ∈ polarDom)
      (hr : rplus a < q 2) :
    Coord.pullback polar (bl a) q = polarBL a q
  inv_polarBL {a : ℝ} {q : V 4} (ha : |a| < 1) (hq : q ∈ polarDom)
      (hr : rplus a < q 2) :
    (polarBL a q)⁻¹ = polarInvBL a q
  det_polarBL {a : ℝ} {q : V 4} (ha : |a| < 1) (hq : q ∈ polarDom)
      (hr : rplus a < q 2) :
    (polarBL a q).det = -((sigmaPolar a (q 2) (q 3) * Real.cos (q 3)) ^ 2)

  contDiffAt_bl {a : ℝ} {p : V 4} (ha : |a| < 1) (hr : rplus a < srad p) :
    ContDiffAt ℝ ω (Function.uncurry bl) (a, p)
  det_bl {a : ℝ} {p : V 4} (ha : |a| < 1) (hr : rplus a < srad p) :
    (bl a p).det = -((sigma a p / srad p ^ 2) ^ 2)
  metric_bl {a : ℝ} {p : V 4} (ha : |a| < 1) (hr : rplus a < srad p) :
    Coord.IsMetricAt ω (bl a) p
  sliced_bl {a : ℝ} {p : V 4} (ha : |a| < 1) (hr : rplus a < srad p) :
    Sliced (bl a p)

  ricci_bl {a : ℝ} {p : V 4} (ha : |a| < 1) (hr : rplus a < srad p) :
    Coord.ricci (bl a) p = 0

export BLTheory (toric_bl rev_bl symm_bl bl_zero pullback_bl inv_polarBL det_polarBL
  contDiffAt_bl det_bl metric_bl sliced_bl ricci_bl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr

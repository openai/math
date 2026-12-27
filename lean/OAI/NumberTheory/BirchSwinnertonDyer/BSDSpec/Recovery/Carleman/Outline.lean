module
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Analytic.Basic


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Complex Set Filter
open scoped Real Topology

def bits (H : ℕ) := (Nat.log 2 H+1 : ℝ)
def reach (H : ℕ) := (H:ℝ) / (20000 * bits H)
def rad (H : ℕ) := (H:ℝ) - 1

def κ := 2 / (3*Real.sqrt 3)

def gap (H : ℕ) (z : ℂ) := max (rad H - ‖z-1‖) (z.re - 1)

/-- Working window. -/
def win (H : ℕ) : Set ℂ :=
  {z | 1 / (4 * rad H) ≤ gap H z ∧ ‖z‖ ≤ 3 * (H:ℝ)^3}

/-- Region where we'll have the weighted residue estimate. -/
def fieldOfView (H : ℕ) : Set ℂ :=
  {z | 4 < gap H z ∧ ‖z‖ < (H:ℝ)^3 - 5}

def hall (H : ℕ) : Set ℂ :=
  {z | -2 ≤ z.re ∧ z.re ≤ (H:ℝ) + 1 ∧ |z.im| ≤ 2}

structure Far (H N : ℕ) (z : ℂ) : Prop where
  small : 10000*N ≤ H^2
  real : z.re = max (N:ℝ) ((H:ℝ)^2 / (10000 * bits H))
  imag : |z.im| ≤ π * z.re

structure Outline (H N : ℕ) (v : ℂ → ℂ) : Prop where
  bound (z : ℂ) : ‖v z‖ ≤ (H:ℝ)^5
  lip (z w : ℂ) : dist (v z) (v w) ≤ (H:ℝ)^7 * dist z w
  nonneg (z : ℂ) : 0 ≤ (v z).re
  left {z : ℂ} : z.re ≤ 1 → (v z).re ≤ κ * rad H * Real.log N
  disk {z : ℂ} : z.re ≤ 1 → ‖v z‖ ≤ H * Real.log N
  analytic {z : ℂ} : z ∈ win H → AnalyticAt ℂ v z
  pos {z : ℂ} : z ∈ win H → 0 < (v z).re
  flat {z : ℂ} : z ∈ win H → ‖z‖ ≤ (H:ℝ)/2 → ‖v z‖ ≤ 5 * H * Real.log N
  sep {z w : ℂ} : z ∈ win H → w ∈ win H →
    Real.log N * dist z w ≤ 1000000 * dist (v z) (v w)
  edge {z : ℂ} : z ∈ win H → (gap H z ≤ 1 / rad H ∨ (H:ℝ)^3 ≤ ‖z‖) →
    (v z).re ≤ max 0 ((z.re-1) * Real.log N) + 1
  near {z : ℂ} : z ∈ hall H → (κ * H - 30) * Real.log N ≤ (v z).re
  far {z : ℂ} : Far H N z →
    0.01 * (H:ℝ)^2 * Real.log N ≤ z.re * ((v z).re - (z.re-1) * Real.log N)

variable {H N : ℕ} {z w : ℂ}

lemma κ_bounds : 0.38 ≤ κ ∧ κ ≤ 0.39 := by
  have hs : 0 < 3 * Real.sqrt 3 := by positivity
  rw [κ, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

lemma bits_ge (H : ℕ) : 1 ≤ bits H := by simp [bits]

lemma log_two_bound : 2/3 ≤ Real.log 2 := by
  convert Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ) ≤ 1) using 1 <;> norm_num

private lemma log_le_bits (hH : (0:ℝ) < H) : Real.log H ≤ bits H * Real.log 2 := by
  have h : (H:ℝ) ≤ 2 ^ (Nat.log 2 H).succ := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le
  simpa [Real.log_pow, bits] using Real.log_le_log hH h

/-- Absolute floor to enter the geometric estimates. -/
def start : ℕ := 10^21

structure Scale (H N : ℕ) : Prop where
  floor : start ≤ H
  lo : 2 ≤ N
  hi : N ≤ H^2

lemma start_re (h : start ≤ H) : 10^21 ≤ (H:ℝ) := by
  exact_mod_cast h

lemma log_open (h : start ≤ H) : 2 ≤ Real.log H := by
  refine le_trans ?_ (Real.log_le_log (by norm_num) (show (2:ℝ)^3 ≤ H by linarith [start_re h]))
  rw [Real.log_pow]
  norm_num
  linarith [log_two_bound]

lemma gap_lip (H : ℕ) : LipschitzWith 1 (gap H) := by
  have h : LipschitzWith 1 (fun z : ℂ => rad H - ‖z-1‖) := by
    refine .of_dist_le_mul (fun x y => ?_)
    simpa [dist_eq_norm_sub, abs_sub_comm] using abs_norm_sub_norm_le (x-1) (y-1)
  have h' : LipschitzWith 1 (fun z : ℂ => z.re - 1) := by
    refine .of_dist_le_mul (fun x y => ?_)
    simpa [dist_eq_norm_sub] using abs_re_le_norm (x-y)
  simpa only [max_self] using! h.max h'

lemma gap_dist (H : ℕ) (z w : ℂ) : gap H z - gap H w ≤ dist z w := by
  refine (le_abs_self _).trans ?_
  simpa [Real.dist_eq] using (gap_lip H).dist_le_mul z w

lemma open_view (H : ℕ) : IsOpen (fieldOfView H) :=
  (isOpen_lt continuous_const (gap_lip H).continuous).inter
    (isOpen_lt continuous_norm continuous_const)

namespace Scale

variable (h : Scale H N)
include h

lemma big : 10000000 ≤ (H:ℝ) := by linarith [start_re h.floor]

lemma logH : 2 ≤ Real.log H := log_open h.floor

lemma small : bits H ≤ 2 * Real.log H := by
  have hH : H ≠ 0 := by exact_mod_cast (show (H:ℝ) ≠ 0 by linarith [h.big])
  have b : (2:ℝ) ^ Nat.log 2 H ≤ H := by exact_mod_cast Nat.pow_log_le_self 2 hH
  have a := Real.log_le_log (by positivity) b
  rw [Real.log_pow] at a
  unfold bits
  linarith [h.logH, mul_le_mul_of_nonneg_left log_two_bound (Nat.cast_nonneg (Nat.log 2 H))]

lemma posH : (0:ℝ) < H := by linarith [h.big]

lemma cube : 2000000 * (Real.log H)^3 ≤ H := by
  calc
    _ ≤ 2000000 * ((H:ℝ) ^ (1/6:ℝ) / (1/6))^3 := by
      have := Real.log_natCast_nonneg H
      gcongr
      exact Real.log_le_rpow_div (by positivity) (by norm_num)
    _ = 432000000 * Real.sqrt H := by
      rw [div_pow, ← Real.rpow_mul_natCast h.posH.le, Real.sqrt_eq_rpow]
      ring_nf
    _ ≤ _ := by
      calc
        _ ≤ Real.sqrt H * Real.sqrt H := by
          gcongr
          exact Real.le_sqrt_of_sq_le (by linarith [start_re h.floor])
        _ = _ := Real.mul_self_sqrt h.posH.le

lemma slow : 4000000 * Real.log H ≤ H := by
  have hh : (2:ℝ) ≤ (Real.log H)^2 := by nlinarith [h.logH]
  linarith [h.cube, mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg H)]

lemma ratio : 100 ≤ reach H := by
  rw [reach, le_div_iff₀ (by linarith [bits_ge H])]
  linarith [h.slow, h.small]

lemma rad_one : 1 ≤ rad H := by unfold rad; linarith [h.big]

lemma rpos : 0 < rad H := by linarith [h.rad_one]

lemma low : 2 ≤ (N:ℝ) := by exact_mod_cast h.lo

lemma high : (N:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast h.hi

lemma ell : 1/2 ≤ Real.log N :=
  (show (1:ℝ)/2 ≤ 2/3 by norm_num).trans (log_two_bound.trans
    (Real.log_le_log (by norm_num) h.low))

lemma logPos : 0 < Real.log N := by linarith [h.ell]

lemma log : Real.log N ≤ 2 * Real.log H := by
  simpa [Real.log_pow] using Real.log_le_log (by linarith [h.low]) h.high

end Scale

lemma near_view (hz : z ∈ fieldOfView H) (hw : dist w z ≤ 1) :
    3 < gap H w ∧ ‖w‖ < (H:ℝ)^3 - 4 := by
  constructor
  · have := gap_dist H z w
    rw [dist_comm] at this
    linarith [hz.1]
  rw [dist_eq_norm_sub] at hw
  linarith [norm_le_norm_sub_add w z, hz.2]

namespace Scale

variable (h : Scale H N)
include h

lemma wide (hz : z ∈ fieldOfView H) (hw : dist w z ≤ 1) : w ∈ win H := by
  obtain ⟨g,e⟩ := near_view hz hw
  constructor
  · rw [div_le_iff₀ (by linarith [h.rpos])]
    nlinarith [h.rad_one]
  · linarith [norm_nonneg w]

lemma inside (hz : z ∈ fieldOfView H) : z ∈ win H := h.wide hz (by simp)

lemma highCube : 20 * (H:ℝ)^2 < (H:ℝ)^3 - 5 := by
  have h1 : 1 ≤ (H:ℝ) := by linarith [h.big]
  linarith [one_le_pow₀ h1 (n := 2),
    mul_le_mul_of_nonneg_right h.big (sq_nonneg (H:ℝ))]

lemma ball_view (hz : ‖z‖ ≤ (H:ℝ)/2) : z ∈ fieldOfView H := by
  have hz' := norm_sub_le z 1
  rw [norm_one] at hz'
  constructor
  · apply lt_max_iff.mpr
    left
    unfold rad
    linarith [h.big]
  · nlinarith [h.highCube, h.big]

lemma wedge_view (hz : 6 ≤ z.re) (hk : z.re ≤ 2 * (H:ℝ)^2)
    (hi : |z.im| ≤ 4 * z.re) : z ∈ fieldOfView H := by
  constructor
  · apply lt_max_iff.mpr
    right
    linarith
  have := norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (by linarith : 0 < z.re)] at this
  linarith [h.highCube]

lemma hall_view (hz : z ∈ hall H) : z ∈ fieldOfView H := by
  obtain ⟨h₁,h₂,h₃⟩ := hz
  rcases le_total 6 z.re with e|e
  · exact h.wedge_view e (by nlinarith [h.big]) (by linarith)
  apply h.ball_view
  linarith [norm_le_abs_re_add_abs_im z, show |z.re| ≤ 6 by rw [abs_le]; exact ⟨by linarith,e⟩,
    h.big]

end Scale

lemma unit_hall (hz : ‖z‖ ≤ 1) : z ∈ hall H := by
  obtain ⟨hl,hr⟩ := abs_le.mp (abs_re_le_norm z)
  exact ⟨by linarith, by linarith, by linarith [abs_im_le_norm z]⟩

namespace Far

lemma lo (hz : Far H N z) : 2 * H * reach H ≤ z.re := by
  rw [hz.real]
  apply le_max_of_le_right
  unfold reach
  exact le_of_eq (by ring)

lemma high (hz : Far H N z) (hs : Scale H N) : (H:ℝ) ≤ z.re := by
  nlinarith only [hz.lo, hs.ratio, hs.big]

lemma pos (hz : Far H N z) (hs : Scale H N) : 0 < z.re :=
  hs.posH.trans_le (hz.high hs)

private lemma up (hz : Far H N z) :
    z.re ≤ (H:ℝ)^2 / 10000 := by
  rw [hz.real]
  have h : 10000*(N:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast hz.small
  exact max_le (by linarith)
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [bits_ge H]))

lemma in_view (hz : Far H N z) (hs : Scale H N) : z ∈ fieldOfView H :=
  hs.wedge_view (by linarith [hz.high hs, hs.big]) (by linarith [hz.up, sq_nonneg (H:ℝ)])
    (hz.imag.trans (mul_le_mul_of_nonneg_right Real.pi_le_four (hz.pos hs).le))

private lemma ready (hz : Far H N z) (hs : Scale H N) :
    z.re * Real.log H ≤ ((H:ℝ)^2 / 10000) * Real.log N := by
  rcases max_choice (N:ℝ) ((H:ℝ)^2 / (10000 * bits H)) with h|h
  · have hn : (H:ℝ) ≤ N := (hz.high hs).trans_eq (hz.real.trans h)
    exact mul_le_mul hz.up (Real.log_le_log hs.posH hn) (by positivity) (by positivity)
  · have e : z.re * bits H = (H:ℝ)^2 / 10000 := by
      rw [hz.real,h]
      have : 0 < bits H := by linarith [bits_ge H]
      field_simp
    refine (mul_le_mul_of_nonneg_left (log_le_bits hs.posH) (hz.pos hs).le).trans ?_
    rw [← mul_assoc,e]
    gcongr
    exact hs.low

lemma gain (hz : Far H N z) (hs : Scale H N) {v : ℂ → ℂ} (hv : Outline H N v) :
    z.re * Real.log N + 90 * Real.log H ≤ (v z).re := by
  apply le_of_mul_le_mul_left _ (hz.pos hs)
  linarith [hv.far hz, hz.ready hs, mul_le_mul_of_nonneg_right hz.up hs.logPos.le,
    mul_nonneg (sq_nonneg (H:ℝ)) hs.logPos.le]

lemma ratio (hz : Far H N z) (hs : Scale H N) :
    2 * H / z.re ≤ 40000 * Real.log H / H := by
  rw [div_le_div_iff₀ (hz.pos hs) hs.posH]
  have lower : (H:ℝ)^2 ≤ z.re * (10000 * bits H) := by
    rw [← div_le_iff₀ (by linarith [bits_ge H]), hz.real]
    exact le_max_right _ _
  linarith [mul_le_mul_of_nonneg_left hs.small (hz.pos hs).le]

end Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

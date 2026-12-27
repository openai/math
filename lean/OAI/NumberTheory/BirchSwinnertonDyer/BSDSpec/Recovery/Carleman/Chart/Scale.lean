module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Outline
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Transport of conformal estimates to disk windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart

open Complex Filter Set
open scoped Real Topology

section Transport

variable {H N : ℕ} (s : Scale H N) {z w : ℂ}
include s

local notation "R" => rad H
local notation "ℓ" => Real.log N
local notation "T" => chart H

private lemma high : 1000 ≤ (H:ℝ) := by linarith [s.big]

private lemma ell_le : ℓ ≤ (H:ℝ) := by linarith [s.slow, s.log, s.big]

omit s in
private lemma rad_lt : R < (H:ℝ) := by unfold rad; linarith

private lemma coords (z : ℂ) : R * T z = z - 1 := by
  exact mul_div_cancel₀ _ (show (R:ℂ) ≠ 0 by exact_mod_cast s.rpos.ne')

private lemma real (z : ℂ) : R * (T z).re = z.re - 1 := by
  rw [← re_ofReal_mul, coords s, sub_re, one_re]

private lemma imag (z : ℂ) : R * (T z).im = z.im := by
  rw [← im_ofReal_mul, coords s, sub_im, one_im, sub_zero]

private lemma size (z : ℂ) : R * ‖T z‖ = ‖z-1‖ := by
  rw [← coords s, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.rpos.le]

private lemma clearance (z : ℂ) : R * clear (T z) = gap H z := by
  rw [clear, mul_max_of_nonneg _ _ s.rpos.le, mul_sub, mul_one, size s, real s, gap]

private lemma raw (z : ℂ) :
    rawV H N z = (R * ℓ : ℝ) * masked H (T z) :=
  _root_.ite_eq_left ⟨by exact_mod_cast high s, s.lo, s.hi⟩

private lemma modulus (z : ℂ) :
    ‖rawV H N z‖ = R * ℓ * ‖masked H (T z)‖ := by
  rw [raw s, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_pos s.rpos s.logPos).le]

private lemma bound (z : ℂ) : ‖rawV H N z‖ ≤ (H:ℝ)^5 := by
  rw [modulus s]
  have hr := s.rpos
  have hl := s.logPos
  calc
    _ ≤ H * H * (H * (H:ℝ)^2) := by
      apply mul_le_mul (mul_le_mul (rad_lt (H := H)).le (ell_le s) hl.le (by positivity)) _
        (by positivity) (by positivity)
      exact (masked_bd (high s) _).2.1.trans (by gcongr; linarith [s.big])
    _ = _ := by ring

private lemma nonneg (z : ℂ) : 0 ≤ (rawV H N z).re := by
  rw [raw s, re_ofReal_mul]
  exact mul_nonneg (mul_pos s.rpos s.logPos).le (masked_bd (high s) _).1

private lemma left_bounds (hz : z.re ≤ 1) :
    (rawV H N z).re ≤ κ * R * ℓ ∧ ‖rawV H N z‖ ≤ H * ℓ := by
  have h : (T z).re ≤ 0 := by nlinarith [real s z, s.rpos]
  obtain ⟨hr, hn⟩ := masked_left (high s) h
  have hp := (mul_pos s.rpos s.logPos).le
  constructor
  · rw [raw s, re_ofReal_mul, mul_assoc κ, mul_comm κ]
    exact mul_le_mul_of_nonneg_left hr hp
  · rw [modulus s]
    exact (mul_le_of_le_one_right hp hn).trans
      (mul_le_mul_of_nonneg_right (rad_lt (H := H)).le s.logPos.le)

private lemma central (hz : ‖z‖ ≤ (H:ℝ)/2) : ‖rawV H N z‖ ≤ 5 * H * ℓ := by
  rw [modulus s, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ s.logPos.le
  have hn := norm_sub_le z 1
  rw [norm_one] at hn
  linarith [size s z, rad_lt (H := H), s.big,
    mul_le_mul_of_nonneg_left (masked_bd (high s) (T z)).2.2 s.rpos.le]

omit s in
private lemma chart_analytic (z : ℂ) : AnalyticAt ℂ T z :=
  (analyticAt_id.sub analyticAt_const).div_const

lemma on_window (hz : z ∈ win H) :
    T z ∈ domain ∧ rawV H N =ᶠ[𝓝 z] fun x => (R * ℓ : ℝ) * g (T x) := by
  obtain ⟨hc, hn⟩ := hz
  have hr := s.rpos
  rw [← clearance s, div_le_iff₀ (by positivity)] at hc
  have hp : 0 < clear (T z) := by
    apply pos_of_mul_pos_right _ hr.le
    exact pos_of_mul_pos_left (by linarith) (show 0 ≤ 4 * R by positivity)
  have hw : 2 < 8 * (H:ℝ)^2 * clear (T z) :=
    lt_of_le_of_lt (show 2 ≤ 8 * R^2 * clear (T z) by linarith) (by
      gcongr
      exact rad_lt (H := H))
  have ht : ‖T z‖ ≤ 4*(H:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hr
    rw [size s]
    apply (norm_sub_le ..).trans
    rw [norm_one]
    unfold rad
    linarith [s.highCube, sq_nonneg (H:ℝ)]
  obtain ⟨hd, hf⟩ := flat (high s) hw ht
  refine ⟨hd, ?_⟩
  filter_upwards [(chart_analytic z).continuousAt.eventually hf] with x hx
  rw [raw s, hx]

private lemma val (hz : z ∈ win H) : (rawV H N z).re = R * ℓ * (g (T z)).re := by
  rw [(on_window s hz).2.self_of_nhds, re_ofReal_mul]

private lemma analytic (hz : z ∈ win H) : AnalyticAt ℂ (rawV H N) z := by
  obtain ⟨hd, he⟩ := on_window s hz
  exact (analyticAt_const.mul ((analytic_g _ hd).comp (chart_analytic z))).congr he.symm

private lemma pos (hz : z ∈ win H) : 0 < (rawV H N z).re := by
  rw [val s hz]
  exact mul_pos (mul_pos s.rpos s.logPos) (g_pos (on_window s hz).1)

private lemma sep (hz : z ∈ win H) (hw : w ∈ win H) :
    ℓ * dist z w ≤ 1000000 * dist (rawV H N z) (rawV H N w) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (by norm_num : (30:ℝ) ≤ 1000000) dist_nonneg)
  obtain ⟨hd, he⟩ := on_window s hz
  obtain ⟨hd', he'⟩ := on_window s hw
  have hp := (mul_pos s.rpos s.logPos).le
  rw [he.self_of_nhds, he'.self_of_nhds, dist_eq_norm (_ * _ : ℂ) _, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hp, ← dist_eq_norm, mul_left_comm 30]
  have h : dist (T z) (T w) = dist z w / R := chart_dist (by linarith [s.big]) ..
  calc
    _ = R * ℓ * dist (T z) (T w) := by rw [h]; field_simp [s.rpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (separation hd hd') hp

private lemma hall_axis (hz : z ∈ hall H) :
    ∃ x : ℝ, 0 ≤ x ∧ R * dist (x:ℂ) (T z) ≤ 4 := by
  let x := max (T z).re 0
  refine ⟨x, le_max_right .., ?_⟩
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, dist_eq_norm, ← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re,
    ofReal_im, zero_sub, neg_mul_neg, ←sq, ←sq, mul_add, ←mul_pow, ←mul_pow,
    imag s]
  have hu : R * (x - (T z).re) ≤ 3 := by
    rw [mul_sub, mul_max_of_nonneg _ _ s.rpos.le, real s, mul_zero]
    exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith [hz.1]))
  have hl := mul_nonneg s.rpos.le (sub_nonneg.mpr (show (T z).re ≤ x from le_max_left ..))
  obtain ⟨hi, hj⟩ := abs_le.mp hz.2.2
  nlinarith

private lemma near (hz : z ∈ hall H) : (κ * H - 30) * ℓ ≤ (rawV H N z).re := by
  obtain ⟨x, hx, hd⟩ := hall_axis s hz
  have hw := s.inside (s.hall_view hz)
  have hg : κ ≤ (g (T z)).re + 20/3 * dist (x:ℂ) (T z) :=
    near_axis (on_window s hw).1 hx
  rw [val s hw, mul_right_comm R]
  apply mul_le_mul_of_nonneg_right _ s.logPos.le
  nth_rw 1 [show (H:ℝ) = R + 1 by unfold rad; ring]
  linarith [mul_le_mul_of_nonneg_left hg s.rpos.le, κ_bounds.2]

private lemma far_wedge (hz : Far H N z) :
    100 ≤ (T z).re ∧ |(T z).im| ≤ 4 * (T z).re := by
  have hr : 200 * H ≤ z.re :=
    le_trans (by nlinarith [s.ratio, s.posH]) hz.lo
  constructor <;> apply le_of_mul_le_mul_left _ s.rpos
  · rw [real s]
    linarith [rad_lt (H := H), s.big]
  rw [mul_left_comm, real s]
  have e : R * |(T z).im| = |z.im| := by rw [← imag s z, abs_mul, abs_of_pos s.rpos]
  rw [e]
  apply hz.imag.trans
  linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (hz.pos s).le, s.big]

private lemma far (hz : Far H N z) :
    0.01 * (H:ℝ)^2 * ℓ ≤ z.re * ((rawV H N z).re - (z.re-1) * ℓ) := by
  rw [val s (s.inside (hz.in_view s)), mul_right_comm R, ← sub_mul, ←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ s.logPos.le
  have ⟨hr, hi⟩ := far_wedge s hz
  have hk := wedge hr hi
  rw [← real s z, ←mul_sub]
  calc
    _ ≤ R^2 * 0.0105 := by unfold rad; nlinarith [s.big]
    _ ≤ (R * (T z).re) * (R * ((g (T z)).re - (T z).re)) := by
      rw [mul_mul_mul_comm, ←sq]
      exact mul_le_mul_of_nonneg_left hk (sq_nonneg _)
    _ ≤ _ := by
      rw [real s]
      refine mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg s.rpos.le ?_)
      exact nonneg_of_mul_nonneg_right (by linarith) (show 0 < (T z).re by linarith)

/- Two kinds of edge. -/

private lemma outside_error (hz : z ∈ win H) (hn : (H:ℝ)^3 ≤ ‖z‖) :
    (rawV H N z).re ≤ (z.re-1)*ℓ + 1 := by
  have ht : (H:ℝ)^2 ≤ ‖T z‖ := by
    apply le_of_mul_le_mul_left _ s.rpos
    rw [size s]
    have h := norm_add_le (z-1) 1
    rw [sub_add_cancel, norm_one] at h
    unfold rad
    nlinarith [s.big]
  rw [val s hz, ← real s z, mul_right_comm R ((T z).re), ← sub_le_iff_le_add',
    ← mul_sub, ← sub_re]
  refine (mul_le_mul_of_nonneg_left (re_le_norm _) (mul_pos s.rpos s.logPos).le).trans ?_
  have hr : R * ℓ ≤ ‖T z‖ :=
    (show _ ≤ _ by rw [sq]; exact mul_le_mul (rad_lt (H := H)).le (ell_le s) s.logPos.le s.posH.le).trans ht
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans
    (outer (on_window s hz).1 (by nlinarith [s.big]))

private lemma corner_error (hz : z ∈ win H) (hc : gap H z ≤ 1/R) :
    (rawV H N z).re ≤ 1 := by
  rw [val s hz]
  have hr := s.rpos
  have hclear : clear (T z) ≤ 1/R^2 := by
    apply le_of_mul_le_mul_left _ hr
    rw [clearance s]
    exact hc.trans_eq (by field_simp)
  have hd : 1/R^2 < 1/8 := by
    rw [div_lt_iff₀ (by positivity)]
    unfold rad
    nlinarith [s.big]
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  rw [one_pow, mul_pow]
  have hl := s.logPos
  refine (mul_le_mul_of_nonneg_left (rim (on_window s hz).1 hclear hd)
    (by positivity : 0 ≤ (R*ℓ)^3)).trans ?_
  field_simp
  unfold rad
  linarith [pow_le_pow_left₀ hl.le s.log 3, s.big, s.cube]

lemma outline : Outline H N (rawV H N) where
  bound := bound s
  lip := rawV_lip H N
  nonneg := nonneg s
  left hz := (left_bounds s hz).1
  disk hz := (left_bounds s hz).2
  analytic := analytic s
  pos := pos s
  flat _ := central s
  sep := sep s
  edge hz hor := by
    rcases hor with hc|hn
    · exact (corner_error s hz hc).trans (le_add_of_nonneg_left (le_max_left ..))
    · exact (outside_error s hz hn).trans (by gcongr; exact le_max_right ..)
  near := near s
  far := far s

end Transport

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart

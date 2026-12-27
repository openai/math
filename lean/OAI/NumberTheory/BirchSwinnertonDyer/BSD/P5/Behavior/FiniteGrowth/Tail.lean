module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Geometry


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P)
variable {x z w : ℂ} {k n : ℕ} {R : ℝ}

variable {T X : ℝ}

def m (T : ℝ) := ⌊T/3⌋₊
def rate (T : ℝ) := (2 : ℝ)^(-T/6)
def ratio (T : ℝ) (w z : ℂ) := (T-z)/(T-w)
def raw (T : ℝ) (w z : ℂ) := log ‖primary (m T) (ratio T w z)‖

lemma m_low (T : ℝ) : T/3 < m T + 1 := Nat.lt_floor_add_one _
lemma m_high (hT : 0 ≤ T) : (m T : ℝ) ≤ T/3 := Nat.floor_le (by positivity)
lemma rate_pos (T) : 0 < rate T := by unfold rate; positivity

private lemma band_width {d : ℝ} (hw : T < ‖w‖)
    (hp : d ≤ dist w (axis T)) (hn : d ≤ dist w (axis (-T))) :
    d ≤ (‖w‖-T) + 2*|w.re| := by
  have hu := Complex.norm_le_abs_re_add_abs_im w
  have hl := Complex.abs_im_le_norm w
  have bd : abs (|w.im| - T) ≤ ‖w‖-T + |w.re| := by
    rw [abs_le]; constructor <;> linarith [abs_nonneg w.re]
  rcases le_total 0 w.im with pos | neg
  · rw [abs_of_nonneg pos] at bd
    rw [dist_eq_norm] at hp
    apply hp.trans ((Complex.norm_le_abs_re_add_abs_im _).trans _)
    simp [axis]; linarith
  · rw [abs_of_nonpos neg, ← neg_add', abs_neg] at bd
    rw [dist_eq_norm] at hn
    apply hn.trans ((Complex.norm_le_abs_re_add_abs_im _).trans _)
    simp [axis]; linarith

private lemma band {d : ℝ} (hT : 2 ≤ T) (hw : T < ‖w‖) (hr : w.re ≤ 1/2)
    (h0 : 0 ≤ d) (hd : d ≤ T)
    (hp : d ≤ dist w (axis T)) (hn : d ≤ dist w (axis (-T))) :
    √2 * (T-1+d/8) ≤ ‖(T:ℂ)-w‖ := by
  have e : |w.re| ≤ 1 - w.re := abs_le.mpr ⟨by linarith, by linarith⟩
  have lo : d-2 ≤ 2*(‖w‖-T-w.re) := by linarith [band_width hw hp hn]
  have lo' := mul_le_mul_of_nonneg_left lo (show 0 ≤ T by linarith)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_ofReal, Complex.re_ofReal_mul, Complex.conj_re, Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖w‖-T)]

lemma numerator (tp : 0 ≤ T) (hz : ‖z‖ ≤ R) : ‖(T:ℂ)-z‖ ≤ T+R := by
  apply (norm_sub_le ..).trans
  simpa [abs_of_nonneg tp] using add_le_add_right hz T

def cutoff (R : ℝ) : ℝ := 64*(R+1)

lemma ratio_half (hw : T < ‖w‖) (hr : w.re ≤ 1/2)
    (hT : cutoff R ≤ T) (hz : ‖z‖ ≤ R) :
    ‖ratio T w z‖ ≤ 3/4 := by
  have rp := (norm_nonneg z).trans hz
  unfold cutoff at hT
  have t : 2 ≤ T := by linarith
  have tp : 0 ≤ T := by linarith
  have lo := band t hw hr le_rfl tp dist_nonneg dist_nonneg
  have s : (7:ℝ)/5 ≤ √2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_sqrt (by norm_num)]; norm_num
  have lo' : 7/5*(T-1) ≤ ‖(T:ℂ)-w‖ := by nlinarith
  rw [ratio,norm_div, div_le_iff₀ (by linarith)]
  linarith [numerator tp hz]

def charge (R : ℝ) := exp (2*(R+1) + 3*log 2/2)

lemma charge_pos (R) : 0 < charge R := exp_pos _

private lemma power_algebra {d t : ℝ} {k : ℕ} (rp : 0 ≤ R) (hT : 2 ≤ T)
    (kl : T/4 ≤ k) (kl' : T/3-3 ≤ k) (ku : k ≤ T)
    (h0 : 0 ≤ d) (hd : d ≤ T)
    (tp : 0 ≤ t) (ht : t ≤ (T+R) / (√2 * (T-1+d/8))) :
    t^k ≤ charge R * rate T * exp (-d/64) := by
  let s := T-1+d/8
  have sp : 0 < s := by unfold s; linarith
  have b : t ≤ exp (((R+1)-d/8)/s - log 2/2) := by
    rw [exp_sub, ← log_sqrt (by positivity), exp_log (by positivity)]
    apply ht.trans
    rw [mul_comm (√2), ← div_div]
    gcongr
    exact le_trans (by
      rw [div_add_one sp.ne']
      unfold s; exact le_of_eq (by ring))
      (add_one_le_exp _)
  have lo : 1/8 ≤ k/s := by rw [le_div_iff₀ sp]; unfold s; linarith
  have hi : k/s ≤ 2 := by rw [div_le_iff₀ sp]; unfold s; linarith
  apply (pow_le_pow_left₀ tp b k).trans
  rw [rate, charge, rpow_def_of_pos (by positivity), ← exp_add, ← exp_add,
    ← exp_nat_mul, exp_le_exp]
  calc
    _ = (R+1)*(k/s) - d/8*(k/s) - k*(log 2/2) := by ring
    _ ≤ (R+1)*2 - d/8*(1/8) - (T/3-3)*(log 2/2) := by
      have : 0 ≤ log 2 := log_nonneg (by norm_num)
      gcongr
    _ = _ := by ring

lemma m_two (hT : 6 ≤ T) : 2 ≤ m T := Nat.le_floor (by push_cast; linarith)

private lemma raw_est {d : ℝ} (hw : T < ‖w‖) (hr : w.re ≤ 1/2)
    (hT : cutoff R ≤ T) (hz : ‖z‖ ≤ R)
    (h0 : 0 ≤ d) (hd : d ≤ T)
    (hp : d ≤ dist w (axis T)) (hn : d ≤ dist w (axis (-T))) :
    |raw T w z| ≤
      12 * charge R * rate T / T * exp (-d/64) * ‖ratio T w z‖^3 := by
  have half := ratio_half hw hr hT hz
  have small : ‖ratio T w z‖ < 1 := half.trans_lt (by norm_num)
  have ne : ratio T w z ≠ 1 := by intro e; rw [e,norm_one] at small; exact lt_irrefl _ small
  have rp := (norm_nonneg z).trans hz
  unfold cutoff at hT
  have t : 2 ≤ T := by linarith
  have tp : 0 < T := by linarith
  have two := m_two (show 6 ≤ T by linarith)
  have lo := m_low T
  have hi := m_high tp.le
  have pow : ‖ratio T w z‖^(m T-2) ≤ charge R * rate T * exp (-d/64) := by
    refine power_algebra rp t ?_ ?_ ?_ h0 hd (norm_nonneg _) ?_
    · rw [Nat.cast_sub two]; push_cast; linarith
    · rw [Nat.cast_sub two]; push_cast; linarith
    · rw [Nat.cast_sub two]; push_cast; linarith
    · rw [ratio,norm_div]
      have : 0 < T-1+d/8 := by linarith
      gcongr
      · exact numerator tp.le hz
      · exact band t hw hr h0 hd hp hn
  rw [raw, ← tailTerm_re _ ne]
  apply ((Complex.abs_re_le_norm _).trans (tail_estimate (m T) small)).trans
  rw [show m T + 1 = m T - 2 + 3 by omega, pow_add]
  have rem : (1 - ‖ratio T w z‖)⁻¹ ≤ 4 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have cp := charge_pos R
  have rp' := rate_pos T
  calc
    _ ≤ charge R * rate T * exp (-d/64) * ‖ratio T w z‖^3 * 4 / (T/3) := by gcongr
    _ = _ := by ring

private lemma raw_near (hw : T < ‖w‖) (hr : w.re ≤ 1/2)
    (hT : cutoff R ≤ T) (hz : ‖z‖ ≤ R) :
    |raw T w z| ≤ 12 * charge R * rate T / T := by
  have tp : 0 < T := by unfold cutoff at hT; linarith [norm_nonneg z]
  apply (raw_est hw hr hT hz le_rfl tp.le dist_nonneg dist_nonneg).trans
  rw [neg_zero, zero_div, exp_zero, mul_one]
  have cp := charge_pos R
  have rp := rate_pos T
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _)
    ((ratio_half hw hr hT hz).trans (by norm_num)))

private def absorbCost := (64:ℝ)^4 * Nat.factorial 4

private lemma absorbCost_pos : 0 < absorbCost := by unfold absorbCost; positivity

private lemma absorb (tp : 0 ≤ T) : T^2 * exp (-√T/64) ≤ absorbCost := by
  have h := (div_le_iff₀ (by positivity)).mp
    (pow_div_factorial_le_exp (√T/64) (by positivity) 4)
  have sq : (√T)^4 = T^2 := by rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt tp]
  rw [div_pow,sq,div_le_iff₀ (by positivity)] at h
  rw [neg_div,exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  unfold absorbCost
  exact h.trans_eq (by ring)

lemma Calm.left (g : Calm P) (hr : residue P w ≠ 0) : w.re ≤ 1/2 :=
  le_of_not_gt (mt g.zero hr)

private def distant (R : ℝ) := 96 * charge R * absorbCost

private lemma distant_pos (R) : 0 < distant R := by
  unfold distant; have := absorbCost_pos; have := charge_pos R; positivity

private lemma raw_far (g : Calm P) (hw : T < ‖w‖) (hr : residue P w ≠ 0)
    (hT : cutoff R ≤ T) (hz : ‖z‖ ≤ R)
    (hp : √T ≤ dist w (axis T)) (hn : √T ≤ dist w (axis (-T))) :
    |raw T w z| ≤ distant R * rate T / ‖w‖^3 := by
  have rp := (norm_nonneg z).trans hz
  have t : 1 ≤ T := by unfold cutoff at hT; linarith
  have tp : 0 < T := by linarith
  have hd : √T ≤ T := by nlinarith [sq_sqrt tp.le]
  apply (raw_est hw (g.left hr) hT hz (sqrt_nonneg _) hd hp hn).trans
  have wp := tp.trans hw
  have le : ‖ratio T w z‖ ≤ 2*T/‖w‖ := by
    rw [ratio,norm_div]
    gcongr
    · exact (numerator tp.le hz).trans (by unfold cutoff at hT; linarith)
    · exact g.dist_ge hr t
  have cp := charge_pos R
  have rp' := rate_pos T
  calc
    _ ≤ 12 * charge R * rate T / T * exp (-√T/64) * (2*T/‖w‖)^3 := by gcongr
    _ = 96 * charge R * (T^2 * exp (-√T/64)) * rate T / ‖w‖^3 := by field_simp; ring
    _ ≤ _ := by unfold distant; gcongr; exact absorb tp.le

lemma M_sqrt (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ T in atTop, ∀ y, |y| ≤ T → C * M y ≤ √T := by
  have hl : (fun T => 3 + log T) =o[atTop] sqrt := by
    apply IsLittleO.add
    · refine isLittleO_const_left.mpr (.inr ?_)
      simpa [Function.comp_def, abs_of_nonneg (sqrt_nonneg _)] using tendsto_sqrt_atTop
    · simpa only [← sqrt_eq_rpow] using isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop 1, (hl.const_mul_left C).bound zero_lt_one] with T hT ht y hy
  rw [one_mul, Real.norm_of_nonneg (sqrt_nonneg T)] at ht
  exact (mul_le_mul_of_nonneg_left (M_height hT hy) hc).trans ((le_abs_self _).trans ht)

lemma weight_sqrt (hl : Loud P) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ∀ y, |y| ≤ T → h.weight (axis y) (√T) ≤ C*T := by
  obtain ⟨C,d,hc,_,hC⟩ := h.control_loud hl
  obtain ⟨K,hk,hK⟩ := H_pow d
  have cp : 0 < C := by linarith
  refine ⟨2*C, ?_⟩
  filter_upwards [eventually_ge_atTop 1, M_sqrt 1 (by norm_num), M_sqrt (C*K) (by positivity)]
    with T hT h₁ h₂ y hy
  have sc : ScaleOK C d y (√T) := by
    refine ⟨by simpa using sqrt_le_sqrt hT, .inr ?_⟩
    apply (mul_le_mul_of_nonneg_left (hK y) cp.le).trans
    rw [← mul_assoc]; exact h₂ y hy
  apply (hC _ _ sc).bound.trans
  have one := h₁ y hy
  rw [one_mul] at one
  calc
    _ ≤ C*(√T + √T)*√T := by gcongr
    _ = 2*C*√T^2 := by ring
    _ = _ := by rw [sq_sqrt (by linarith)]

lemma raw_tail (g : Calm P) (hl : Loud P) (R : ℝ) (rp : 0 ≤ R) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ∀ z, ‖z‖ ≤ R → ∀ X,
      |∑ w ∈ h.atoms X \ h.atoms T, residue P w * raw T w z| ≤ C * rate T := by
  obtain ⟨B,hB⟩ := h.weight_sqrt hl
  have summ := h.moment (by norm_num) h.slope_two (show (2:ℝ)<3 by norm_num)
  let S := ∑' w, invWeight P 3 w
  refine ⟨24*charge R*B + S*distant R, ?_⟩
  filter_upwards [hB, eventually_ge_atTop (cutoff R)] with T bound hT z hz X
  have tp : 0 < T := by unfold cutoff at hT; linarith
  have rp' := rate_pos T
  have cp := charge_pos R
  have dp := distant_pos R
  let cost w := |residue P w * raw T w z|
  let pool := h.atoms X \ h.atoms T
  let near y w := dist w (axis y) ≤ √T
  have out w (hw : w ∈ pool) : T < ‖w‖ ∧ residue P w ≠ 0 :=
    ⟨h.annulus hw, (h.mem_atoms.mp (Finset.mem_sdiff.mp hw).1).2⟩
  classical
  have close y (hy : |y| ≤ T) (s : Finset ℂ) (sub : s ⊆ pool) :
      ∑ w ∈ s with near y w, cost w ≤ 12*charge R*B * rate T := by
    calc
      _ ≤ ∑ w ∈ s with near y w, |residue P w| * (12*charge R*rate T/T) := by
        apply Finset.sum_le_sum
        intro w hw
        obtain ⟨far,ne⟩ := out w (sub (Finset.mem_filter.mp hw).1)
        unfold cost; rw [abs_mul]
        gcongr
        exact raw_near far (g.left ne) hT hz
      _ ≤ B*T * (12*charge R*rate T/T) := by
        rw [← Finset.sum_mul]
        gcongr
        apply le_trans _ (bound y hy)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
        intro w hw
        obtain ⟨hw,hwy⟩ := Finset.mem_filter.mp hw
        exact h.mem_diskAtoms.mpr ⟨hwy, (out w (sub hw)).2⟩
      _ = _ := by field_simp
  apply (Finset.abs_sum_le_sum_abs ..).trans
  change ∑ w ∈ pool, cost w ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not pool (near T),
    ← Finset.sum_filter_add_sum_filter_not (pool.filter fun w => ¬ near T w) (near (-T))]
  have plus := close T (by simp [abs_of_pos tp]) _ le_rfl
  have minus := close (-T) (by simp [abs_of_pos tp]) _
    (Finset.filter_subset (fun w => ¬ near T w) _)
  rw [show (24*charge R*B + S*distant R)*rate T = 12*charge R*B*rate T +
      (12*charge R*B*rate T + S*(distant R*rate T)) by ring]
  apply add_le_add plus; apply add_le_add minus
  let s := (pool.filter fun w => ¬ near T w).filter fun w => ¬ near (-T) w
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (summ.sum_le_tsum s (fun _ _ => invWeight_nonneg ..)) (by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w hw
  obtain ⟨hw,no'⟩ := Finset.mem_filter.mp hw
  obtain ⟨hw,no⟩ := Finset.mem_filter.mp hw
  obtain ⟨far,ne⟩ := out w hw
  unfold cost; rw [abs_mul, invWeight, rpow_ofNat]
  apply (mul_le_mul_of_nonneg_left (raw_far g far ne hT hz
    (le_of_not_ge no) (le_of_not_ge no')) (abs_nonneg _)).trans
  exact le_of_eq (by ring)

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Room.Objective
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Integrating over band lengths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

open intervalIntegral MeasureTheory Filter Set
open Real (log exp)
open scoped Topology

/- Elementary uniform bounds on the parameters in use. -/

theorem exp_le {x : ℝ} (hx : -4 ≤ x) : exp (-x) ≤ 100 :=
  calc
    _ ≤ exp (↑(4:ℕ) * 1) := Real.exp_le_exp.mpr (by push_cast; linarith)
    _ = exp 1 ^ 4 := Real.exp_nat_mul _ _
    _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ _ := by norm_num

theorem log2_lo : 0.69 < log 2 := lt_trans (by norm_num) Real.log_two_gt_d9

theorem log2_hi : log 2 < 0.70 := Real.log_two_lt_d9.trans (by norm_num)

theorem log_P {P : ℕ} (hP : P = 2 ∨ P = 3) : 0.69 < log P :=
  log2_lo.trans_le <| Real.log_le_log zero_lt_two (by rcases hP with rfl|rfl <;> norm_num)

theorem log_side {N : ℕ} (hn : 0 < N) : 0 ≤ log N :=
  Real.log_nonneg (by exact_mod_cast show 1 ≤ N from hn)

namespace Room

variable (R : Room)

theorem p_mul_le {x y : ℝ} (hx : -4 ≤ x) : R.p x y * R.d ≤ 100 := by
  rw [p, div_mul_cancel₀ _ R.dp.ne']
  exact (sub_le_self _ (Real.exp_pos _).le).trans (exp_le hx)


theorem p_le {x y : ℝ} (hx : -4 ≤ x) : R.p x y ≤ 100 := by
  apply le_of_mul_le_mul_right _ R.dp
  exact (R.p_mul_le hx).trans (by linarith [R.hd])

theorem expand_mul {x y e : ℝ} (hx : -4 ≤ x-e) (hy : -4 ≤ y)
    (he : 0 ≤ e) :
    (R.p (x-e) (y+e) - R.p x y) * R.d ≤ 200*e := by
  have h (z : ℝ) (hz : -4 ≤ z) :
      exp (-z) - exp (-(z+e)) ≤ 100*e :=
    calc
      _ = exp (-z) * (1-exp (-e)) := by rw [neg_add, Real.exp_add]; ring
      _ ≤ exp (-z) * e := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-e)]) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le hz) he
  rw [p, p, ← sub_div, div_mul_cancel₀ _ R.dp.ne']
  have := h _ hx
  rw [sub_add_cancel] at this
  linarith [h _ hy]

/- Center and length coordinates. -/

def mid (m : ℕ) (z : ℝ) (N : ℕ) (s t : ℝ) : ℝ :=
  if 0 < t then R.B m (z-t/2) (z+t/2) N s else 0

def J (m : ℕ) (z T : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, R.mid m z N s t

variable {m : ℕ} (hm : 0 < m) {z a b T : ℝ} {N : ℕ} {s : ℝ}
include hm


theorem integrable (hn : 0 < N) (hs : 0 ≤ s) :
    IntervalIntegrable (R.mid m z N s) volume a b := by
  let f := R.mid m z N s
  let g := fun t => R.p (z-t/2) (z+t/2) * R.d * log N + s * m * t
  have hg : Continuous g := by unfold g p; fun_prop
  have hh : Monotone (fun t => f t + g t) := by
    intro t v h
    change R.mid .. + g t ≤ R.mid .. + g v
    unfold mid g
    by_cases ht : 0 < t
    · rw [ite_eq_left ht, ite_eq_left (ht.trans_le h)]
      linear_combination R.B_sub_le hm (show z-t/2 < z+t/2 by linarith) hn
        (show z-v/2 ≤ z-t/2 by linarith) (show z+t/2 ≤ z+v/2 by linarith) hs
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (R.p_mono
        (show z-v/2 ≤ z-t/2 by linarith) (show z+t/2 ≤ z+v/2 by linarith)) R.dp.le)
      (log_side hn)
    rw [ite_eq_right ht]
    split
    · have h₂ : s * m * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp ht)
      linear_combination h₁ + h₂ + R.lower_le_B hm (show z-v/2 < z+v/2 by linarith) hn hs
    · exact add_le_add le_rfl <| add_le_add h₁ (mul_le_mul_of_nonneg_left h (by positivity))
  have : IntervalIntegrable (fun t => f t + g t - g t) volume a b :=
    hh.intervalIntegrable.sub (hg.intervalIntegrable ..)
  simpa only [add_sub_cancel_right] using this


theorem J_le_of_uniform (hT : 0 ≤ T) (hn : 0 < N) (hs : 0 ≤ s) {A : ℝ}
    (h : ∀ t ∈ Ioo 0 T, R.B m (z-t/2) (z+t/2) N s ≤ A) :
    R.J m z T N s ≤ T * A := by
  have := intervalIntegral.integral_mono_on_of_le_Ioo hT (R.integrable hm hn hs)
    intervalIntegrable_const
    (fun t ht => (ite_eq_left ht.1).trans_le (h t ht))
  simpa [J] using this

theorem J_small (hT : 0 ≤ T) (hn : 0 < N) (hs : 0 ≤ s) :
    R.J m z T N s ≤ T * (s * (R.d * log N)) := by
  refine R.J_le_of_uniform hm hT hn hs (fun t ht => ?_)
  have : z - t/2 < z + t/2 := by linarith [ht.1]
  exact (R.B_zero_le hm this hn hs).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr this.le))) hs)

theorem J_nonneg (hT : 0 ≤ T) (hn : 0 < N) {P : ℕ} (hP : P = 2 ∨ P = 3)
    (ht : T ≤ log P) (hd : P^m ∣ N) (hs : 0 ≤ s) :
    0 ≤ R.J m z T N s := by
  apply intervalIntegral.integral_nonneg hT
  intro t h
  unfold mid
  split
  · exact R.B_nonneg hm (by linarith) hn hP (by linarith [h.2]) hd hs
  · exact le_rfl


theorem J_width {K} (hT : 0 ≤ T) (hk : 0 < K) (hn : 0 < N) (hs : 0 ≤ s) :
    R.J m z T K s ≤ R.J m z T N s + T * (s * R.d * (K / (N:ℝ))) := by
  unfold J
  have : T * (s * R.d * (K / (N:ℝ))) = ∫ _ in (0:ℝ)..T, s * R.d * (K / (N:ℝ)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [this, ← intervalIntegral.integral_add (R.integrable hm hn hs) intervalIntegrable_const]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hT (R.integrable hm hk hs)
    ((R.integrable hm hn hs).add intervalIntegrable_const) ?_
  intro t h
  simp only [mid, ite_eq_left h.1]
  exact R.width_le hm (by linarith [h.1]) hk hn hs

theorem J_le_of_cofinal (hT : 0 ≤ T) (hn : 0 < N) (hs : 0 ≤ s)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {g : ℕ → ℝ} {v : ℝ}
    (hg : Tendsto g atTop (𝓝 v))
    (h : ∀ᶠ n in atTop, R.J m z T (M n) s ≤ g n) :
    R.J m z T N s ≤ v := by
  have ht : Tendsto (fun n => N / (M n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hM)
  have ht' : Tendsto (fun n => g n + T * (s * R.d * (N / (M n : ℝ)))) atTop (𝓝 v) := by
    simpa only [mul_zero, add_zero] using hg.add ((ht.const_mul (s * R.d)).const_mul T)

  refine ge_of_tendsto ht' ?_
  filter_upwards [h, hM.eventually (eventually_gt_atTop 0)] with n hc hm'
  exact (R.J_width hm hT hn hm' hs).trans (add_le_add hc le_rfl)

theorem J_tendsto_pow (hT : 0 ≤ T) (hs : 0 ≤ s) {P : ℕ} (hP : 0 < P)
    {b : ℝ} (h : ∀ N, 0 < N → R.J m z T N s ≤ b) :
    ∃ l ≤ b, Tendsto (fun n : ℕ => R.J m z T (P^n) s) atTop (𝓝 l) := by
  have mono : Monotone (fun n : ℕ => R.J m z T (P^n) s) := by
    intro n k hle
    refine intervalIntegral.integral_mono_on_of_le_Ioo hT (R.integrable hm (pow_pos hP _) hs)
      (R.integrable hm (pow_pos hP _) hs) ?_
    intro t h
    rw [mid, ite_eq_left h.1, mid, ite_eq_left h.1]
    exact R.width_dvd hm (by linarith [h.1]) (pow_pos hP _) (pow_pos hP _)
      (pow_dvd_pow _ hle) hs
  exact ⟨_, ciSup_le (fun n => h _ (pow_pos hP _)), tendsto_atTop_ciSup mono
    ⟨b, by rintro _ ⟨n,rfl⟩; exact h _ (pow_pos hP _)⟩⟩

end Room
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

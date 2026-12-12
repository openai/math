module

public import OAI.NumberTheory.ABC.Assembly.Setup

public section

namespace OAI.NumberTheory.ABC

open Real

variable {σ : Scale}

namespace Scale

/-- Aperture at most one quarter. -/
theorem a_le (σ : Scale) : σ.a ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (le_trans (by norm_num) σ.hS).trans
    (le_self_pow₀ σ.S_gt_one.le (by decide))

theorem inv_a (σ : Scale) : 1 / σ.a = σ.S ^ 7 := by
  simp [a]

end Scale

namespace Assembly.Plan

variable {seed : Seed σ} (r : Plan seed)

theorem start_le_hub : r.start ≤ r.hub := by
  rw [r.start_eq]
  exact (σ.mul_power_le (by norm_num) (by decide)).trans r.hub_lo

theorem start_pos : 0 < r.start := by
  rw [r.start_eq]
  exact mul_pos (by norm_num) (pow_pos σ.S_pos _)

theorem hub_pos : 0 < r.hub := r.start_pos.trans_le r.start_le_hub

theorem hub_le_far (i) : r.hub ≤ r.far i := by
  obtain ⟨t,h⟩ := r.far_grid i
  rw [h]
  apply le_mul_of_one_le_left r.hub_pos.le
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem far_pos (i) : 0 < r.far i := r.hub_pos.trans_le (r.hub_le_far i)

/-- Starting threshold for box expansion. -/
theorem threshold : (σ.S ^ 7)^8 ≤ r.start := by
  rw [r.start_eq, ← pow_mul]
  exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide : 7*8 ≤ 196)).trans
    (le_mul_of_one_le_left (pow_nonneg σ.S_pos.le _) (by norm_num))

theorem threshold' : (seed.s : ℝ) ^ 4 ≤ r.start := by
  apply le_trans _ r.threshold
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) seed.s_hi 4).trans
    (pow_le_pow_right₀ σ.S_gt_one.le (by decide))

/-- Input mask budget. -/
theorem budget_start : 4 * (seed.s : ℝ)^3 * r.start ≤ σ.B := by
  have h := σ.S_pos
  rw [r.start_eq]
  calc
    _ ≤ 4 * σ.S^3 * (100 * σ.S^196) := by gcongr; exact seed.s_hi
    _ = 400 * σ.S^199 := by ring
    _ ≤ σ.S^200 := σ.mul_power_le (by norm_num) (by decide)

/-- Output mask budget. -/
theorem budget_hub : 4 * (seed.s : ℝ)^3 * r.hub ≤ σ.cmask * σ.B := by
  have h := σ.S_pos
  have h' := r.hub_pos
  calc
    _ ≤ 4 * σ.S^3 * (2 * σ.S^214) := by
      gcongr
      · exact seed.s_hi
      · exact r.hub_hi
    _ = 8 * σ.S^217 := by ring
    _ ≤ σ.S^220 := σ.mul_power_le (by norm_num) (by decide)
    _ = σ.S^20 * σ.S^200 := by ring

/-- At the far scale the encoded input is small, for central matching. -/
theorem y_small (i j) : |(r.y i j : ℝ)| ≤ exp (r.far i / 2) := by
  have cardinal : (Fintype.card seed.Axis : ℝ) ≤ exp (seed.H i / seed.k) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr Fintype.card_pos), le_div_iff₀ seed.k_pos, mul_comm]
    exact seed.H_ge_log i
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(r.A j x : ℝ) * seed.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : seed.Axis, exp (2 * seed.H i / seed.k) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs, r.signs, Int.cast_one, one_mul]
      exact seed.small i x
    _ = (Fintype.card seed.Axis : ℝ) * exp (2 * seed.H i / seed.k) := by simp
    _ ≤ exp (seed.H i / seed.k) * exp (2 * seed.H i / seed.k) :=
      mul_le_mul_of_nonneg_right cardinal (exp_pos _).le
    _ ≤ exp (r.far i / 2) := by
      rw [← exp_add, exp_le_exp, mul_div_assoc]
      linarith [r.far_lo i, r.far_pos i]

/-- Leakage of the initial expansion. -/
theorem leak_start :
    exp (-r.start / (64 * seed.s)) ≤ exp (-σ.lam * σ.B) := by
  have hs : 0 < (seed.s : ℝ) := Nat.cast_pos.mpr seed.s_pos
  rw [exp_le_exp, neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity), r.start_eq]
  have h := σ.S_pos
  calc
    _ ≤ σ.lam * σ.B * (64 * σ.S) := by
      have := σ.lam_pos
      have := σ.B_pos
      gcongr
      exact seed.s_hi
    _ = 64 * σ.S ^ 196 := by unfold Scale.lam Scale.B; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Leakage of the three follow-on moves. -/
theorem leak_after (i) :
    exp (-r.hub / (64 * seed.s)) + exp (-r.far i / (16 * seed.s)) +
      exp (-r.hub / (64 * seed.s)) ≤ exp (-σ.kappa * σ.B) := by
  have hs : 0 < (seed.s : ℝ) := Nat.cast_pos.mpr seed.s_pos
  have hhub := r.hub_pos
  have hfar := r.far_pos i
  calc
    _ ≤ 3 * exp (-r.hub / (64 * seed.s)) := by
      have h : exp (-r.far i / (16 * seed.s)) ≤ exp (-r.hub / (64 * seed.s)) := by
        rw [neg_div, neg_div, exp_le_exp, neg_le_neg_iff]
        gcongr
        · exact r.hub_le_far i
        · norm_num
      linarith
    _ ≤ exp 2 * exp (-r.hub / (64 * seed.s)) := by
      gcongr
      exact le_trans (by norm_num) (add_one_le_exp 2)
    _ ≤ exp (-σ.kappa * σ.B) := by
      rw [← exp_add, exp_le_exp, neg_div, neg_mul]
      have h : 2 + σ.kappa * σ.B ≤ r.hub / (64 * seed.s) := by
        have S := σ.S_pos
        rw [le_div_iff₀ (by positivity), Scale.kappa, Scale.B, ← pow_add]
        calc
          _ ≤ 3 * σ.S ^ 211 * (64 * σ.S) := by
            gcongr
            · change 2 + σ.S ^ 211 ≤ _
              linarith only [one_le_pow₀ (n := 211) σ.S_gt_one.le]
            · exact seed.s_hi
          _ = 192 * σ.S ^ 212 := by ring
          _ ≤ σ.S ^ 214 := σ.mul_power_le (by norm_num) (by decide)
          _ ≤ _ := r.hub_lo
      linarith

private theorem travel_price :
    60 * exp r.hub / seed.k ≤ σ.zeta * σ.gamma / 4 := by
  have hS := σ.S_pos
  have h : (240 * σ.S ^ 4) * exp r.hub ≤ seed.k := by
    calc
      _ ≤ exp (σ.S ^ 214) * exp (2 * σ.S ^ 214) := by
        gcongr
        · calc
            _ ≤ σ.S ^ 214 := σ.mul_power_le (by norm_num) (by decide)
            _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
        · exact r.hub_hi
      _ = exp (3 * σ.S ^ 214) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (σ.S ^ 225) := exp_le_exp.mpr (σ.mul_power_le (by norm_num) (by decide))
      _ ≤ _ := seed.k_lo
  rw [div_le_iff₀ seed.k_pos]
  calc
    _ = σ.zeta * σ.gamma / 4 * ((240 * σ.S ^ 4) * exp r.hub) := by
      unfold Scale.zeta Scale.gamma
      field_simp; ring
    _ ≤ _ := by
      have := σ.zeta_pos
      have := σ.gamma_pos
      gcongr

/-- Height costs of the initial and follow-on transports together.
The order in the sum matches matrix multiplication. -/
theorem height {T q : ℕ} (f : Fits σ T q) (i) :
    let a := (q : ℝ) * r.hub * exp r.start
    let b := (q : ℝ) * r.far i * exp r.hub
    (b + 0 + b) + a ≤ σ.zeta * (T * seed.H i) / (4 * σ.n) := by
  intro a b
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hH := seed.H_pos i
  have hn : 0 < (σ.n : ℝ) := Nat.cast_pos.mpr σ.n_pos
  calc
    _ ≤ 3 * b := by
      have h : a ≤ b := by
        have := r.far_pos i
        unfold a b
        gcongr
        · exact r.hub_le_far i
        · exact r.start_le_hub
      linarith
    _ ≤ 3 * (q * (20 * (seed.H i / seed.k)) * exp r.hub) := by
      unfold b
      gcongr
      exact r.far_hi i
    _ = 60 * exp r.hub / seed.k * (q * seed.H i) := by ring
    _ ≤ σ.zeta * σ.gamma / 4 * (q * seed.H i) :=
      mul_le_mul_of_nonneg_right r.travel_price (by positivity)
    _ = σ.zeta * ((σ.gamma * σ.n * q) * seed.H i) / (4 * σ.n) := by field_simp
    _ ≤ _ := by
      have := σ.zeta_pos
      gcongr
      exact f.lo

end Assembly.Plan
end OAI.NumberTheory.ABC

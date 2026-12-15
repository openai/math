module

public import OAI.NumberTheory.Beal.Packet.Laws

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

variable {q : ℕ}

/-- Depth to try to reach for a leaf. -/
def ramp (H : ℝ) (i : Fin q) : ℝ := H - H / q * i.val

/-- Depth received in output first jet. -/
def top₁ (a : Angle) (H : ℝ) (i : Fin q) : ℝ :=
  (1-a.η) / 2 * (H + ramp H i)

/-- Depth received in output second jet. -/
def top₂ (a : Angle) (H : ℝ) (i : Fin q) : ℝ :=
  (1-a.η) / 2 * ramp H i

/-- Two-leaf charge at batch index i. -/
def charge (a : Angle) (D : Band) (e H M : ℝ) (i : Fin q) : ℝ :=
  e * 2 * (a.leaf D).len * max (ramp H i - M) 0

/-- Two-jet rebate at index i (conservatively: subtract both layer capacities
through depth d, even if reporting a negative rebate). -/
def rebate (a : Angle) (D : Band) (e H d : ℝ) (i : Fin q) : ℝ :=
  e * D.len * (top₁ a H i + top₂ a H i - 2 * d)

/-- Error bound for taper account. -/
def waste (a : Angle) (D : Band) (e H M : ℝ) (q : ℕ) : ℝ :=
  e * (D.len * (H / q / 2 + M^2 / H + 2 * a.η * H) + 6 * a.η * H)

variable {H : ℝ}

theorem ramp_nonneg (h : 0 < H) (i : Fin q) : 0 ≤ ramp H i := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  rw [ramp, sub_nonneg]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le)
    (div_pos h hq).le).trans_eq (div_mul_cancel₀ H hq.ne')

theorem ramp_le (h : 0 < H) (i : Fin q) : ramp H i ≤ H := sub_le_self _ (by positivity)

theorem tops (a : Angle) (h : 0 < H) (i : Fin q) :
    0 ≤ top₂ a H i ∧ top₂ a H i ≤ top₁ a H i ∧ top₁ a H i ≤ H := by
  have hl := ramp_nonneg h i
  have hm : 0 ≤ 1 - a.η := by linarith [a.small]
  unfold top₁ top₂
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h.le)
    (by positivity), ?_⟩
  linear_combination (ramp_le h i) / 2 + (H + ramp H i) * a.pos.le / 2

variable {i j k : Fin q}

theorem tops_feed (a : Angle) (h : 0 < H) (hk : i.val + j.val = k.val) :
    top₁ a H k ≤ (1-a.η) / 2 * (ramp H i + ramp H j) ∧
    top₂ a H k ≤ (1-a.η) / 2 * min (ramp H i) (ramp H j) := by
  have eq : ramp H i + ramp H j = H + ramp H k := by
    simp only [ramp, ← hk, Nat.cast_add]
    ring
  rw [top₁, eq]
  exact ⟨le_rfl, mul_le_mul_of_nonneg_left
    (le_min (by linarith [ramp_le h j]) (by linarith [ramp_le h i])) (by linarith [a.small])⟩

theorem tops_wrap (a : Angle) (hk : i.val + j.val = k.val + q) :
    top₂ a H k ≤ (1-a.η) / 2 * (ramp H i + ramp H j) := by
  have pq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have eq : ramp H i + ramp H j = ramp H k := by
    have hk' : (i.val : ℝ) + j.val = (k.val : ℝ) + q := by exact_mod_cast hk
    unfold ramp
    linear_combination -(H / q) * hk' - div_mul_cancel₀ H pq.ne'
  rw [top₂, eq]

private def quad (H M z : ℝ) : ℝ :=
  z * (H-z) / 2 + max (M-z) 0 ^ 2

private theorem quad_step (M z : ℝ) {u : ℝ} (hu : 0 < u) :
    z - H / 2 + 2 * max (M-z) 0 ≤
      u/2 + (quad H M (z-u) - quad H M z) / u := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hu]
  unfold quad
  rcases le_total (M-z) 0 with hx|hx
  · rw [max_eq_right hx]
    linear_combination sq_nonneg (max (M-(z-u)) 0)
  · rw [max_eq_left hx, max_eq_left (by linarith)]
    linear_combination sq_nonneg u

private theorem ramp_sum (h : 0 < H) (hq : 0 < q) {M : ℝ} (hM : 0 ≤ M) :
    ∑ i : Fin q, (ramp H i - H / 2 + 2 * max (M - ramp H i) 0) ≤
      q * (H / q / 2 + M^2 / H) := by
  let u := H / q
  let f (k : ℕ) := quad H M (H - u * k)
  have hu : 0 < u := by unfold u; positivity
  have hends : f q - f 0 ≤ M^2 := by
    have huq : u * q = H := div_mul_cancel₀ _ (by positivity)
    simp only [f, huq, sub_self, Nat.cast_zero, mul_zero, sub_zero, quad, zero_mul,
      zero_div, zero_add, max_eq_left hM]
    exact sub_le_self _ (sq_nonneg _)
  calc
    _ ≤ ∑ i : Fin q, (u/2 + (f (i.val + 1) - f i.val) / u) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hstep : f (i.val + 1) = quad H M (ramp H i - u) := by
        rw [show ramp H i = H - u * i.val from rfl, sub_sub]
        simp only [f, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [hstep]
      exact quad_step M (ramp H i) hu
    _ = q * (u/2) + (f q - f 0) / u := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => f (k+1) - f k),
        Finset.sum_range_sub]
    _ ≤ q * (u/2) + M^2 / u := by gcongr
    _ = _ := by unfold u; rw [div_div_eq_mul_div]; ring

/-- Accounting for one packet index, all slots and all batch coordinates. -/
theorem ramp_account (a : Angle) (D : Band) (h : 0 < H) (hq : 0 < q) {M e : ℝ}
    (hM : 0 ≤ M) (he : 0 ≤ e) (d : ℝ) :
    ∑ i : Fin q, (charge a D e H M i - rebate a D e H d i) ≤
      q * (waste a D e H M q - 2 * e * D.len * (M - d)) := by
  have hη := a.pos
  have hD := D.len_pos
  let C := e * (D.len * (2 * a.η * H) + 6 * a.η * H) - 2 * e * D.len * (M-d)
  calc
    _ ≤ ∑ i : Fin q, (e * D.len * (ramp H i - H/2 + 2 * max (M-ramp H i) 0) + C) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ht : max (ramp H i - M) 0 = ramp H i - M + max (M-ramp H i) 0 := by
        rw [add_max, sub_add_sub_cancel, sub_self, add_zero, max_comm]
      have hu : max (ramp H i - M) 0 ≤ H :=
        max_le ((sub_le_self _ hM).trans (ramp_le h i)) h.le
      have hv : 0 ≤ max (ramp H i - M) 0 := le_max_right ..
      have hr : top₁ a H i + top₂ a H i ≥ ramp H i + H/2 - 2 * a.η * H := by
        unfold top₁ top₂
        linear_combination a.η * (ramp_le h i) + a.η * h.le / 2
      unfold charge rebate C
      linear_combination
        (2 * e * max (ramp H i - M) 0) * (a.leaf_len_le D)
        + (2 * e * D.len) * ht + (6 * e * a.η) * hu + (e * D.len) * hr
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      unfold C waste
      linear_combination (e * D.len) * (ramp_sum h hq hM)

end OAI.NumberTheory.Beal.Calibration.Taper

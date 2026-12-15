module

public import OAI.NumberTheory.Beal.Rate

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

/-- Half-width of the central range. -/
@[expose] public def cap : ℤ := 100000000000000000000
/-- Number of steps per unit exponent. -/
@[expose] public def res : ℤ := 1000000

theorem cap_pos : 0 < cap := by decide

section

noncomputable section

variable (s : Rate)

def step : ℝ := log (s.r 1) / res

theorem step_big : 10^24 ≤ step s := by
  have hr : (res : ℝ) = 10^6 := by norm_num [res]
  rw [step, hr, le_div_iff₀ (by positivity : (0 : ℝ) < 10^6)]
  simpa only [← pow_add] using s.log_big'

theorem one_le_step : 1 ≤ step s := (by norm_num : (1 : ℝ) ≤ 10^24).trans (step_big s)

theorem seam : 2 * ((cap:ℝ) * step s) ≤ exp (step s) := by
  have h0 : 0 ≤ step s := zero_le_one.trans (one_le_step s)
  have hB : 4 * (cap:ℝ) ≤ step s :=
    (show 4 * (cap:ℝ) ≤ 10^24 by norm_num [cap]).trans (step_big s)
  linarith [mul_le_mul_of_nonneg_right hB h0,
    Real.quadratic_le_exp_of_nonneg h0]

/-- Log coordinates on the ladder. -/
def f (i : ℤ) : ℝ :=
  if _ : cap < i then exp (f (i-cap))
  else if _ : i < -cap then - exp (f (-i-cap))
  else i * step s
termination_by i.natAbs
decreasing_by
  all_goals have := cap_pos; omega

theorem f_core {i} (hl : -cap ≤ i) (hh : i ≤ cap) :
    f s i = i * step s := by
  rw [f, dite_eq_right hh.not_gt, dite_eq_right hl.not_gt]

theorem f_tail {i} (hi : cap < i) :
    f s i = exp (f s (i-cap)) := by rw [f, dite_eq_left hi]

theorem f_low {i} (hi : i < -cap) :
    f s i = -exp (f s (-i-cap)) := by
  have hh : ¬ cap < i := by have := cap_pos; omega
  rw [f, dite_eq_right hh, dite_eq_left hi]

@[simp] theorem f_zero : f s 0 = 0 := by
  rw [f_core s (by decide) (by decide), Int.cast_zero, zero_mul]

theorem f_one : f s 1 = step s := by
  rw [f_core s (by decide) (by decide), Int.cast_one, one_mul]

@[simp] theorem f_neg (i) : f s (-i) = -f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h, f_low s (neg_lt_neg h), neg_neg]
  rcases lt_or_ge i (-cap) with h'|h'
  · rw [f_low s h', f_tail s (by omega : cap < -i), neg_neg]
  rw [f_core s h' h, f_core s (neg_le_neg h) (by omega), Int.cast_neg, neg_mul]

theorem f_add_cap {i} (hi : 0 < i) :
    f s (i+cap) = exp (f s i) := by
  rw [f_tail s (by omega : cap < i+cap), add_sub_cancel_right]

theorem f_nonneg {i} (hi : 0 ≤ i) : 0 ≤ f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h]
    positivity
  rw [f_core s ((by decide : -cap ≤ 0).trans hi) h]
  exact mul_nonneg (by exact_mod_cast hi) (zero_le_one.trans (one_le_step s))

theorem one_le_f {i} (hi : 0 < i) : 1 ≤ f s i := by
  rcases lt_or_ge cap i with h|h
  · rw [f_tail s h]
    exact one_le_exp (f_nonneg s (sub_nonneg.mpr h.le))
  rw [f_core s ((by decide : -cap ≤ 0).trans hi.le) h]
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  exact one_le_mul_of_one_le_of_one_le hi' (one_le_step s)

theorem gap_aux (i : ℤ) (hi : 0 ≤ i) :
    1 + f s i ≤ f s (i+1) ∧ (cap ≤ i → 2 * f s i ≤ f s (i+1)) := by
  have hc := cap_pos
  rcases lt_or_ge i cap with h|h
  · refine ⟨?_, fun hn => (h.not_ge hn).elim⟩
    rw [f_core s (i := i) (by omega) h.le,
      f_core s (i := i+1) (by omega) (by omega), Int.cast_add, Int.cast_one,
      add_mul, one_mul]
    rw [add_comm]
    gcongr
    exact one_le_step s
  suffices hh : 2 * f s i ≤ f s (i+1) from
    ⟨(by rw [two_mul] at hh
         exact (add_le_add (one_le_f s (hc.trans_le h)) le_rfl).trans hh), fun _ => hh⟩
  rcases h.eq_or_lt with rfl|h
  · rw [add_comm, f_add_cap s zero_lt_one, f_one, f_core s (by decide) le_rfl]
    exact seam s
  have ih := (gap_aux (i-cap) (by omega)).1
  rw [f_tail s h, f_tail s (by omega : cap < i+1), show i+1-cap=i-cap+1 by omega]
  calc
    _ ≤ exp 1 * _ := mul_le_mul_of_nonneg_right
      (by simpa only [one_add_one_eq_two] using add_one_le_exp 1) (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr ih
termination_by i.toNat
decreasing_by have := cap_pos; omega

theorem gap (i) : 1 + f s i ≤ f s (i+1) := by
  rcases lt_or_ge i 0 with h|h
  · have t := (gap_aux s (-(i+1)) (by omega)).1
    rw [f_neg, show -(i+1)+1 = -i by omega, f_neg] at t
    linarith
  exact (gap_aux s i h).1

theorem f_strictMono : StrictMono (f s) := by
  apply strictMono_int_of_lt_succ
  intro i
  exact (lt_add_of_pos_left _ zero_lt_one).trans_le (gap s i)

end

end

@[expose] public section

/-- Upper product rounding in the core-core case. -/
def plusCore (i j : ℤ) : ℤ :=
  if cap < i+j then cap+1
  else if i+j < -cap then -cap
  else i+j

/-- Upper product rounding when the first index is furthest out. -/
def plusTail (i j : ℤ) : ℤ :=
  if i == -j then 0
  else if 0 < j then i+1 else i

/-- Product, rounded up. -/
def plus (i j : ℤ) : ℤ :=
  if i.natAbs ≤ cap.toNat && j.natAbs ≤ cap.toNat then plusCore i j
  else if i.natAbs < j.natAbs then plusTail j i
  else plusTail i j

/-- Square root, rounded up. -/
def half (i : ℤ) : ℤ :=
  if cap < i then i
  else if i < -cap then i+1
  else (i+1) / 2

end

noncomputable section

variable (s : Rate)

theorem plusCore_bound {i j : ℤ} (hi : i.natAbs ≤ cap.toNat) (hj : j.natAbs ≤ cap.toNat) :
    f s i + f s j ≤ f s (plusCore i j) := by
  have hc := cap_pos
  unfold plusCore
  split
  · refine (add_le_add ((f_strictMono s).monotone (show i ≤ cap by omega))
      ((f_strictMono s).monotone (show j ≤ cap by omega))).trans ?_
    rw [← two_mul]
    exact (gap_aux s cap hc.le).2 le_rfl
  · rw [f_core s (i := i) (by omega) (by omega),
        f_core s (i := j) (by omega) (by omega), ← add_mul, ← Int.cast_add]
    split
    · next h =>
        rw [f_core s le_rfl (by omega : -cap ≤ cap)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le)
          (zero_le_one.trans (one_le_step s))
    · rw [f_core s (i := i+j) (by omega) (by omega)]

theorem plusTail_bound {i j : ℤ} (hi : cap.toNat < i.natAbs) (hj : j.natAbs ≤ i.natAbs) :
    f s i + f s j ≤ f s (plusTail i j) := by
  unfold plusTail
  simp only [beq_iff_eq]
  split
  · next h => rw [h, f_neg, neg_add_cancel, f_zero]
  have hc := cap_pos
  split
  · rcases lt_or_ge i 0 with h|h
    · have h1 : f s j ≤ f s (-(i+1)) :=
        (f_strictMono s).monotone (by omega)
      have h2 := (gap_aux s (-(i+1)) (by omega)).2 (by omega)
      rw [show -(i+1)+1 = -i by omega, f_neg, f_neg] at h2
      rw [f_neg] at h1
      linarith only [h1, h2]
    · have h1 : f s j ≤ f s i := (f_strictMono s).monotone (by omega)
      refine (add_le_add le_rfl h1).trans ?_
      rw [← two_mul]
      exact (gap_aux s i h).2 (by omega)
  · have : f s j ≤ f s 0 := (f_strictMono s).monotone (by omega)
    exact add_le_of_nonpos_right (by simpa using this)

theorem plus_bound (i j : ℤ) :
    f s i + f s j ≤ f s (plus i j) := by
  unfold plus
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h => exact plusCore_bound s h.1 h.2
  split
  · rw [add_comm]
    exact plusTail_bound s (by omega) (by omega)
  exact plusTail_bound s (by omega) (by omega)

theorem half_bound (i : ℤ) :
    f s i ≤ 2 * f s (half i) := by
  have hc := cap_pos
  unfold half
  split
  · rw [two_mul]
    exact le_add_of_nonneg_right (f_nonneg s (by omega))
  split
  · have h := (gap_aux s (-(i+1)) (by omega)).2 (by omega)
    rw [show -(i+1)+1 = -i by omega, f_neg, f_neg, mul_neg] at h
    exact neg_le_neg_iff.mp h
  rw [f_core s (i := i) (by omega) (by omega),
      f_core s (i := (i+1)/2) (by omega) (by omega), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_step s))
  exact_mod_cast (show i ≤ 2 * ((i+1)/2) by omega)

end

public section
noncomputable section

variable (s : Rate)

/-- Ladder indexed by integer. Definition hidden; use the rounding lemmas. -/
def L (i : ℤ) := exp (f s i)

theorem L_pos (i) : 0 < L s i := exp_pos _

theorem L_strictMono : StrictMono (L s) := exp_strictMono.comp (f_strictMono s)

theorem L_zero : L s 0 = 1 := by rw [L, f_zero, exp_zero]

theorem L_neg (i) : L s (-i) = (L s i)⁻¹ := by rw [L, f_neg, exp_neg]; rfl

theorem L_gap {i j} (h : i < j) : 2 * L s i ≤ L s j := by
  have e : 2 ≤ exp 1 := by simpa only [one_add_one_eq_two] using add_one_le_exp 1
  refine (mul_le_mul_of_nonneg_right e (L_pos ..).le).trans ?_
  rw [L, L, ← exp_add]
  exact exp_le_exp.mpr ((gap s i).trans ((f_strictMono s).monotone (by omega)))

theorem L_mul (i j) : L s i * L s j ≤ L s (plus i j) := by
  unfold L
  rw [← exp_add]
  exact exp_le_exp.mpr (plus_bound ..)

theorem L_mul_lower (i j) : L s (-(plus (-i) (-j))) ≤ L s i * L s j := by
  have h := plus_bound s (-i) (-j)
  rw [f_neg, f_neg, ← neg_add] at h
  unfold L
  rw [← exp_add, f_neg]
  exact exp_le_exp.mpr (by simpa only [neg_neg] using neg_le_neg h)

theorem L_sqrt (i) : √(L s i) ≤ L s (half i) := by
  refine (sqrt_le_iff).mpr ⟨(L_pos ..).le, ?_⟩
  unfold L
  rw [sq, ← exp_add, ← two_mul]
  exact exp_le_exp.mpr (half_bound ..)

theorem L_sqrt_lower (i) : L s (-half (-i)) ≤ √(L s i) := by
  refine le_sqrt_of_sq_le ?_
  have h := half_bound s (-i)
  unfold L
  rw [sq, ← exp_add, ← two_mul, f_neg, mul_neg]
  rw [f_neg] at h
  exact exp_le_exp.mpr (by simpa only [neg_neg] using neg_le_neg h)

theorem L_one_big : 10^30 ≤ L s 1 := by
  rw [L, f_one]
  refine le_trans ?_ (seam s)
  have hc : 0 ≤ (cap : ℝ) := by exact_mod_cast cap_pos.le
  calc
    _ ≤ 2 * ((cap : ℝ) * 10^24) := by norm_num [cap]
    _ ≤ _ := by gcongr; exact step_big s

theorem L_rate (k : ℤ) (hk : (k*res).natAbs ≤ cap.toNat) :
    s.r k = L s (k*res) := by
  have := cap_pos
  apply log_injOn_pos (s.r_pos k) (L_pos ..)
  rw [L, log_exp, f_core s (i := k*res) (by omega) (by omega), s.log_r, step,
    Int.cast_mul, mul_assoc]
  rw [mul_div_cancel₀ _ (by norm_num [res] : (res:ℝ) ≠ 0)]

theorem L_exp {i} (hi : 0 < i) : exp (L s i) = L s (i+cap) := by
  unfold L
  rw [f_add_cap s hi]

theorem L_log {i} (hi : cap < i) : log (L s i) = L s (i-cap) := by
  unfold L
  rw [log_exp, f_tail s hi]

theorem L_log_neg (i) : log (L s (-i)) = - log (L s i) := by rw [L_neg, log_inv]

theorem L_log_big {i} (hi : 0 < i) : 1 ≤ log (L s i) := by
  rw [L, log_exp]
  exact one_le_f s hi

theorem L_log_core {i} (hi : i ≤ cap) : log (L s i) ≤ L s 1 := by
  rw [L, log_exp, L, f_one]
  refine ((f_strictMono s).monotone hi).trans ?_
  rw [f_core s (by decide) le_rfl]
  refine le_trans ?_ (seam s)
  rw [two_mul]
  have hs := one_le_step s
  have hc := cap_pos
  exact le_add_of_nonneg_right (by positivity)

end
end

end OAI.NumberTheory.Beal.Rate.Ladder

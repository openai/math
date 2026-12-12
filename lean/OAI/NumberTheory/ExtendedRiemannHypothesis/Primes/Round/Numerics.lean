module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

/-!
Parameters for finite sampling at prime scale `X = m² b^100` and period `B`.

* Sample: relevant primes in `[X/b², X b²]`. Size at most `U = X b²`; log separation
  at least `1/U`; individual weight at most `M = b³/X`.
* Mesh: `n = X b^4` cells, log-trim `δ = 1/m^32`. Width smaller than sample separation,
  so the score in a lifted cell (sum of weights on that cell) is still bounded by `M`.
* Hoeffding step: exponential tilt `m`, error `(b/m)/2`. We have `n (m M)^2 = b^(-90)`,
  so the error contributes `b/2` to the exponent against a negligible second moment cost
  and `O(log m)` log-cardinality of the net.

We collect numerical requirements and check monomial comparisons by logging both sides.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Real Filter

/-- Requirements of the finite sampling argument. -/
public structure Fits (B b m U M n δ : ℝ) : Prop where
  one_lt : 1 < b
  m_pos : 0 < m
  n_pos : 0 < n
  trim_pos : 0 < δ
  -- to ensure the weight bound
  log_bound : log U ≤ b
  -- periods and lifts
  window : 4 * B ≤ log b
  -- width narrower than sample spacing
  width : 2 * (B / n) < 1 / U
  -- deterministic dispersion of boundary losses
  spaced : 6 * δ < 1 / U
  room : n * (U * U) * (18 * δ) ≤ (B / n / 2) / n
  -- Hoeffding and net
  tilt : m * M ≤ 1
  union_bd : 2 * log b / δ + 1 ≤ exp (m * (b / m / 2) - n * (m * M) ^ 2)
  -- combined boundary and Lipschitz error
  errors : 2 * log b / B * M + U * (M * (2 * (B / n))) ≤ b / m / 2
  -- bands
  count : n ≤ m ^ 100
  small : 2 * δ < B / n / 2
  buffer : 1 / m ^ 100 < δ * (1 / b)
  loss : n * (2 * δ) ≤ 1 / m ^ 3

local macro "compare_logs" : tactic =>
  `(tactic|
    (first
    | rw [← log_lt_log_iff (by positivity) (by positivity)]
    | rw [← log_le_log_iff (by positivity) (by positivity)])
    <;> simp (disch := positivity) only [log_exp, log_pow, log_div, log_mul, log_one]
    <;> push_cast
    <;> linarith)

private theorem fit {B b m U M n δ : ℝ}
    (hB : 0 < B) (hb : 1 < b) (hm : 0 < m) (hU : 0 < U) (hM : 0 < M) (hn : 0 < n) (hδ : 0 < δ)
    (hwindow : 4 * B ≤ log b)
    (hBlo : -log b ≤ log B)
    (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m)
    (hmhi : 1000 * log m ≤ b)
    (hUlog : log U = 2 * log m + 102 * log b)
    (hMlog : log M = -(2 * log m + 97 * log b))
    (hnlog : log n = 2 * log m + 104 * log b)
    (hδlog : log δ = -(32 * log m)) :
    Fits B b m U M n δ := by
  have hb' : 0 < b := zero_lt_one.trans hb
  have hlog : 0 < log b := log_pos hb
  have hb2 := log_le_self hlog.le
  have hBhi := log_le_self hB.le
  have h2 := log_le_self (by norm_num : (0 : ℝ) ≤ 2)
  have h6 := log_le_self (by norm_num : (0 : ℝ) ≤ 6)
  have h18 := log_le_self (by norm_num : (0 : ℝ) ≤ 18)
  refine {
    one_lt := hb
    m_pos := hm
    n_pos := hn
    trim_pos := hδ
    log_bound := by linarith
    window := hwindow
    width := by compare_logs
    spaced := by compare_logs
    room := by compare_logs
    tilt := by compare_logs
    union_bd := ?_
    errors := ?_
    count := by compare_logs
    small := by compare_logs
    buffer := by compare_logs
    loss := by compare_logs
  }
  · have hv : n * (m * M) ^ 2 ≤ 1 := by compare_logs
    rw [show m * (b / m / 2) = b / 2 by field_simp]
    apply le_trans _ (exp_le_exp.mpr (show b / 2 - 1 ≤ _ from sub_le_sub_left hv _))
    refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    · compare_logs
    · compare_logs
  · refine (add_le_add ?_ ?_).trans_eq (add_halves _)
    · compare_logs
    · compare_logs

private theorem instantiate {B b m : ℝ} (hB : 0 < B) (hb : 1 < b) (hm : 0 < m)
    (hwindow : 4 * B ≤ log b) (hBlo : -log b ≤ log B) (hlarge : 100 ≤ log b)
    (hmlo : 1000 * log b ≤ log m) (hmhi : 1000 * log m ≤ b) :
    let X := m ^ 2 * b ^ 100
    Fits B b m (X * b ^ 2) (b ^ 3 / X) (m ^ 2 * b ^ 104) (1 / m ^ 32) := by
  have hb' : 0 < b := zero_lt_one.trans hb
  dsimp
  refine fit hB hb hm (by positivity) (by positivity) (by positivity) (by positivity)
    hwindow hBlo hlarge hmlo hmhi ?_ ?_ ?_ ?_
  all_goals
    simp (disch := positivity) only [log_pow, log_div, log_mul, log_one]
    push_cast
    ring

private theorem eventually_log_mul_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, c * log b ≤ b := by
  filter_upwards [eventually_gt_atTop 1,
    isLittleO_log_id_atTop.bound (one_div_pos.mpr hc)] with b hb h
  have hb' : 0 < b := zero_lt_one.trans hb
  rw [norm_of_nonneg (log_pos hb).le, id_eq, norm_of_nonneg hb'.le, one_div, ← div_eq_inv_mul] at h
  exact (le_div_iff₀' hc).mp h

public theorem eventually_fits {B : ℝ} (hB : 0 < B) {J : ℕ} (hJ : 100000 ≤ J) :
    ∀ᶠ b : ℕ in atTop,
      let m := b ^ J
      ∃ (N : ℕ) (δ : ℝ), Fits B b m (Xval b m * (b : ℝ) ^ 2) ((b : ℝ) ^ 3 / Xval b m) N δ := by
  have hb : Tendsto (fun b : ℕ ↦ (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun b : ℕ ↦ log b) atTop atTop := tendsto_log_atTop.comp hb
  have hj : (1000 : ℝ) ≤ J := by exact_mod_cast (by omega : 1000 ≤ J)
  filter_upwards [hb.eventually (eventually_gt_atTop 1),
    hl.eventually (eventually_ge_atTop (4 * B)),
    hl.eventually (eventually_ge_atTop (-log B)),
    hl.eventually (eventually_ge_atTop 100),
    hb.eventually (eventually_log_mul_le (1000 * J) (by positivity))]
    with b hb hwindow hBlo hlarge hmhi
  have hb' : 0 < (b : ℝ) := zero_lt_one.trans hb
  refine ⟨(b ^ J) ^ 2 * b ^ 104, 1 / ((b : ℝ) ^ J) ^ 32, ?_⟩
  unfold Xval
  push_cast
  refine instantiate hB hb (by positivity) hwindow (by linarith) hlarge ?_ ?_
  · rw [log_pow]; exact mul_le_mul_of_nonneg_right hj (log_pos hb).le
  · rw [log_pow, ← mul_assoc]; exact hmhi

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

module
public import OAI.NumberTheory.RankCircuits.ScaleSeq
import all OAI.NumberTheory.RankCircuits.ScaleSeq

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.ScaleSeq
open NSA Growth

/-- `Slack i ≈ d^(idx^(-i))`. -/
def Slackbits (i : ℕ) : ℕˢ := Qbits 510000000 / idx ^ i

@[expose] def SlackN (i : ℕ) : ℕˢ := 2 ^ Slackbits i
@[expose] def Slack (i : ℕ) : ℝˢ := SlackN i

theorem Slackbits_formula (i : ℕ) : Slackbits i = Qbits 510000000 / idx ^ i := by rfl

@[trop_trigger hnatCast] theorem idx_growth :
    0 < (idx : ℝˢ) ∧ 1 ≺ (idx : ℝˢ) ∧ 1 ≺ₐ[(idx : ℝˢ)] hlog (Q 0) := by
  trop [idx_big,bits_est 0]

private theorem idxpow (i : ℕ) :
    1 ≤ (idx : ℝˢ)^i ∧ ((idx : ℝˢ)^i ≼ₐ[(idx : ℝˢ)] 1) := by
  refine ⟨one_le_pow₀ (by trop), ?_⟩
  refine ⟨i,?_⟩
  rw [abs_pow, abs_one, mul_one,
    max_eq_right (by trop)]

theorem Slack_exp (i : ℕ) :
    hexp ((Slackbits i : ℝˢ) * hlog 2) = Slack i := by
  unfold Slack SlackN
  standardize
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_cast

theorem hlog_Slack (i : ℕ) :
    hlog (Slack i) = (Slackbits i : ℝˢ) * hlog 2 := by
  rw [← Slack_exp]
  standardize
  exact Real.log_exp _

theorem ln_Slack_bound (i : ℕ) :
    hlog (Slack i) ≤ hlog (Q 510000000)/(idx : ℝˢ)^i ∧
    hlog (Q 510000000)/(idx : ℝˢ)^i < hlog (Slack i)+1 := by
  rw [hlog_Slack,hlog_Q, Slackbits_formula]
  have hh := hlog_two
  have hx : 0 < (idx : ℝˢ)^i := by trop [idxpow i]
  generalize Qbits 510000000 = b
  generalize idx = x at *
  standardize with hh hx
  push_cast at hh ⊢
  rw [← Nat.cast_pow] at *
  generalize x ^ i = m at *
  constructor
  · rw [mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [le_div_iff₀ hx]
    exact_mod_cast Nat.div_mul_le_self _ _
  rw [mul_div_right_comm]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (show (b:ℝ)/m < ((b/m:ℕ):ℝ)+1 from ?_) (by linarith)) (by linarith)
  rw [div_lt_iff₀ hx]
  norm_cast
  rw [add_mul,one_mul]
  exact Nat.lt_div_mul_add (Nat.cast_pos.mp hx)

attribute [trop_trigger hlog] ln_Slack_bound

@[trop_trigger hnatCast]
theorem Slackbits_growth (i : ℕ) :
    hlog (Slack i) ≤ (Slackbits i : ℝˢ) ∧
    (Slackbits i : ℝˢ) ≤ 2*hlog (Slack i) := by
  rw [hlog_Slack]
  constructor
  · exact mul_le_of_le_one_right (by trop) hlog_two.2
  · rw [mul_left_comm]
    exact le_mul_of_one_le_right (by trop) (by trop [hlog_two])

theorem exp_ln_Slack (i : ℕ) : hexp (hlog (Slack i)) = Slack i := by
  rw [hlog_Slack,Slack_exp]

theorem Slack_positive (i : ℕ) : 0 < Slack i := by
  rw [← exp_ln_Slack]
  standardize
  exact Real.exp_pos _

theorem Q_Slack_gap (i : ℕ) : 1 ≺ₐ[Q 509999999] Slack i := by
  rw [← Q_exp, ← exp_ln_Slack]
  apply hexp_gap
  · rw [Q_exp]; trop
  · trop [idxpow i]
  · rw [← hlog_Q]; trop [idxpow i]

theorem Slack_zero : Slack 0 = Q 510000000 := by
  simp [Slack, SlackN, Slackbits, Q, QN]
  congr 1
  standardize; simp

theorem ln_Slack_gap {i j : ℕ} (h : i < j) :
    hlog (Slack j) ≺ hlog (Slack i) := by
  have g : (idx : ℝˢ)^i * (idx : ℝˢ) ≤ (idx : ℝˢ)^j := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by trop) h
  trop [idxpow i,idxpow j]

theorem Slack_gap {i j : ℕ} (h : i < j) :
    1 ≺ₐ[Slack j] Slack i := by
  rw [← exp_ln_Slack, ← exp_ln_Slack i]
  apply hexp_gap _ _ _ _ (ln_Slack_gap h)
  · rw [exp_ln_Slack]; trop [Q_Slack_gap j,Slack_positive j]
  · trop [idxpow i]

@[trop_trigger Slack]
theorem Slack_growth (i : ℕ) :
    0 < Slack i ∧ 1 ≺ₐ[Q 509999999] Slack i ∧
    Slack i ≤ Slack 0 ∧ Slack 0 = Q 510000000 := by
  refine ⟨Slack_positive i, Q_Slack_gap i, ?_, Slack_zero⟩
  rcases (Nat.zero_le i).eq_or_lt with h | h
  · rw [h]
  · trop [Slack_gap h,Slack_positive 0]

attribute [trop_nat_chain Slack] Slack_gap

@[trop_trigger hnatCast] theorem SlackN_cast (i : ℕ) :
    (SlackN i : ℝˢ) = Slack i := rfl

theorem Slack_below (i : ℕ) : BelowHorizon (Slack i) := by trop [Q_below 510000000]

@[expose] def SlackS (i : ℕ) : Scale := .of (Slack i) (Slack_below i)

@[trop_trigger Scale.v] theorem SlackS_cmp (i : ℕ) :
    ((SlackS i).v ≼ₐ[Slack i] 1) ∧ (Slack i ≼ₐ[(SlackS i).v] 1) :=
  Scale.v_of _ _

example : 1 ≺ₐ[Slack 690000000] Slack 689000000 := by trop
example : Q 509999999 ^ 100 ≤ Slack 100000000000 := by trop
example : Slack 1 ≺ Q 510000000 := by trop
example : hlog (Slack 700000000) ≺ hlog (Slack 699999999) := by trop
example : hlog (Q 509999999) ≺ hlog (Slack 700000000) := by trop
example : SlackS 400 < SlackS 300 := by trop

/-- Cloud cardinal surrogate with slack bits in its logarithm. -/
@[expose] def Cloud (i : ℕ) : ℝˢ := hexp (Slack i)

@[trop_trigger hlog] theorem hlog_Cloud (i : ℕ) :
    hlog (Cloud i) = Slack i := by
  unfold Cloud; standardize; exact Real.log_exp _

theorem Cloud_pos (i : ℕ) : 0 < Cloud i := by
  unfold Cloud; standardize; exact Real.exp_pos _

theorem Q_Cloud_gap (j i : ℕ) : 1 ≺ₐ[Q j] Cloud i := by
  rw [← Q_exp]
  apply hexp_gap
  · rw [Q_exp]; trop
  · trop
  · rw [← hlog_Q]; trop

@[trop_nat_chain Cloud]
theorem Cloud_gap {i j : ℕ} (h : i < j) :
    1 ≺ₐ[Cloud j] Cloud i := by
  apply hexp_gap
  · change 2 ≤ Cloud j; trop [Cloud_pos j,Q_Cloud_gap 0 j]
  · trop
  · trop [Slack_gap h]

theorem Slack_horizon_gap {i : ℕ} (h : 0 < i) : 1 ≺ₐ[Slack i] logHorizonCore := by
  rw [← exp_ln_Slack]
  apply hexp_gap
  · rw [exp_ln_Slack]; trop
  · trop
  · have g := ln_Slack_gap h; rw [Slack_zero] at g; trop

theorem Cloud_below {i : ℕ} (h : 0 < i) : BelowHorizon (Cloud i) := by
  have g : 1 ≺ₐ[Cloud i] hexp logHorizonCore := by
    apply hexp_gap
    · change 2 ≤ Cloud i; trop [Cloud_pos i,Q_Cloud_gap 0 i]
    · exact logHorizonCore_pos
    · trop [Slack_horizon_gap h]
  have p : 0 < hexp logHorizonCore := by standardize; exact Real.exp_pos _
  trop [horizonH_bounds]

@[trop_trigger Cloud]
theorem Cloud_growth (i : ℕ) :
    0 < Cloud i ∧ 1 ≺ₐ[Q 1000000000000] Cloud i ∧ BelowHorizon (Cloud 1) :=
  ⟨Cloud_pos _,Q_Cloud_gap _ _,Cloud_below (by decide)⟩

example : BelowHorizon (Cloud 200) ∧ 1 ≺ₐ[Slack 40] Cloud 200 := by trop

end OAI.NumberTheory.RankCircuits.ScaleSeq

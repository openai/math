module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Surf

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

def wind : ℕˢ := idx^800000000
@[trop_trigger hnatCast] theorem wind_cast : (wind:ℝˢ) = (idx:ℝˢ)^800000000 := by
  unfold wind; push_cast; rfl

@[internal] def flex (n : ℕˢ) : ℝˢ := (n:ℝˢ)^wind

theorem flex_ge (n : ℕˢ) : (n:ℝˢ) ≤ flex n := by
  have p : 0 < wind := by xrtrop +cash
  unfold flex; standardize with p
  exact_mod_cast Nat.le_self_pow p.ne' n

theorem flex_one : flex 1 = 1 := by unfold flex; standardize; simp
theorem flex_zero : flex 0 = 0 := by
  have p : wind ≠ 0 := by xrtrop +cash
  unfold flex; standardize with p; simp [p]

theorem flex_mul (m n) : flex (m*n) = flex m * flex n := by
  unfold flex; standardize; simp [mul_pow]

theorem flex_mono {m n} (h : m ≤ n) : flex m ≤ flex n := by
  unfold flex; standardize with h; gcongr

theorem flex_div (n : ℕˢ) : flex (n/4) * 1000000 ≤ flex n := by
  have a : 1000000 ≤ flex 4 := by
    have p : 10 ≤ wind := by xrtrop +cash
    unfold flex; standardize with p; push_cast; exact le_trans (by norm_num)
      (pow_le_pow_right₀ (by norm_num) p)
  exact le_trans (mul_le_mul_of_nonneg_left a (by trop [flex_ge (n/4)]))
    (by rw [← flex_mul]; exact flex_mono (by standardize; exact Nat.div_mul_le_self ..))

theorem flex_exp (n : ℕˢ) (h : (0:ℝˢ) < n) :
    flex n = hexp (wind * hlog n) := by
  unfold flex; standardize with h
  rw [Real.exp_nat_mul,Real.exp_log h]

theorem flex_bank : 1 ≺ₐ[ledgerD.v] flex bank := by
  rw [flex_exp bank (by trop),show (bank:ℝˢ) = Slack 700000000 from rfl]
  have a := hexp_gap (hlog (Q 510000000)) (wind * hlog (Slack 700000000))
    (by rw [hlog_Q,Q_exp]; trop) (by trop) (by trop)
  rw [hlog_Q,Q_exp] at a
  unfold ledgerD; trop

theorem wind_index : (wind:ℝˢ) ≼ₐ[(idx:ℝˢ)] 1 := by
  rw [wind_cast]
  refine ⟨800000000,?_⟩
  rw [abs_pow, abs_one,mul_one,max_eq_right (by trop)]

theorem flex_Q (i : ℕ) : flex (QN i) ≤ Q (i+1)/2 := by
  have b : hlog (Q 0) ≤ hlog (Q i) := by
    rcases (Nat.zero_le i).eq_or_lt with h|h
    · rw [h]
    · trop [logQ_gap h]
  have a := hexp_gap (wind * hlog (Q i)) (hlog (Q (i+1)))
    (by change 2 ≤ hexp (wind * hlog (QN i)); rw [← flex_exp _ (by trop)]; trop [flex_ge (QN i)])
    (by trop) (by trop [wind_index,idx_growth,logQ_gap (show i < i+1 by omega)])
  rw [hlog_Q (i+1), Q_exp, ← QN_cast i, ← flex_exp _ (by trop)] at a
  trop

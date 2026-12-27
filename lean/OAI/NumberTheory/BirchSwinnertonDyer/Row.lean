module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis

import OAI.NumberTheory.BirchSwinnertonDyer.Moments
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Truncate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Score.Prices

/-!
# Three moments with no counts
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Taylor.Page.Score

open Real

variable {P : Page}

open Polynomial in
private theorem dot_triangle (m : P.Moments 3) (s : S) :
    dot s (P.h 3) =
      s.a*P.g 3 0 + s.b*(2*P.g 3 1) + s.c*(4*P.g 3 2 - P.g 3 1) +
      s.d*(8*P.g 3 3 - 4*P.g 3 2) := by
  have h2 : (2*X-X^2 : ℝ[X])^2 = 4*X^2-4*X^3+X^4 := by ring
  have h3 : (2*X-X^2 : ℝ[X])^3 = 8*X^3-12*X^4+6*X^5-X^6 := by ring
  simp only [dot, m.triangle]
  norm_num [Finset.sum_range_succ, h2, h3, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
  ring

private theorem rank_value (m : P.Moments 3) :
    dot rank (P.h 3) = -6 * P.g 3 3 := by
  rw [dot_triangle m]
  simp only [rank]
  push_cast
  ring

private theorem T_value (hr : P.r = 2) :
    P.T 3 3 = P.g 3 0 + P.g 3 1 + P.g 3 2 + P.g 3 3 + mid := by
  rw [T, show Finset.Icc 1 3 = ({1,2,3} : Finset ℕ) by decide]
  norm_num [v, hr, mid]
  ring

private theorem lower_value (m : P.Moments 3) (hr : P.r = 2) :
    dot lower (P.h 3) - mid = -P.T 3 3 := by
  rw [dot_triangle m, T_value hr]
  simp only [lower]
  push_cast
  ring

private theorem upper_value (m : P.Moments 3) (hr : P.r = 2) :
    P.T 3 3 ≤ dot upper (P.h 3) + mid - cost := by
  have hm : 0 ≤ P.v 3 3 - P.v 3 2 / 4 + P.v 3 1 / 64 := by
    apply (((m.weights 3 (by decide)).sub
      ((m.weights 2 (by decide)).div_const 4)).add
      ((m.weights 1 (by decide)).div_const 64)).nonneg
    intro t
    have h : 0 ≤ (P.m t:ℝ) * weight 3 t * (weight 3 t - 1/8)^2 := by
      unfold weight
      positivity
    linear_combination h
  calc
    _ ≤ P.T 3 3 + 2.4 * (P.v 3 3 - P.v 3 2 / 4 + P.v 3 1 / 64) :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hm)
    _ = _ := by
      rw [dot_triangle m, T_value hr]
      simp only [upper,cost,v,hr]
      push_cast
      ring

private theorem finish (m : P.Moments 3)
    (hn : 0 < P.N) (h389 : P.N ≤ 389) (hB : 0 < P.B)
    {t : Nat.Primes → ℤ} (hb : P.Bounds t)
    (ha : ∀ p : Nat.Primes, Allowed p (t p) (P.det p)) :
    P.Row := by
  have hm : -6 * P.g 3 3 ≤ 2.6 := by
    have h1 := score_le hb ha rank
    rw [rank_value m] at h1
    have h2 := (Rat.cast_le (K := ℝ)).mpr total_rank
    push_cast at h2
    linarith only [h1,h2,rank_arch hn h389,budgets.1]
  have he : 2*P.v 3 3 + P.r = -6 * P.g 3 3 := by unfold v; push_cast; ring
  have hv (h : P.r = 2) : P.v 3 3 ≤ 0.3 := by
    rw [h, Nat.cast_ofNat] at he
    linarith only [he, hm]
  constructor
  · obtain ⟨_,_,h⟩ := m.decay
    have hr : (P.r:ℝ) < 3 := by
      linarith only [he,hm,(h 3 (by decide)).1]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hr)
  · exact lt_of_le_of_lt hm (by norm_num)
  · exact fun h => lt_of_le_of_lt (hv h) (by norm_num)
  · intro hr hn'
    have ht : -P.T 3 3 ≤ 0.36 := by
      rw [← lower_value m hr]
      have hh := (Rat.cast_le (K := ℝ)).mpr total_lower
      push_cast at hh
      linarith only [score_le hb ha lower, lower_arch hn', hh, budgets.2.1]
    refine (log_lt_log_iff (by norm_num) hB).mp (log_targets.1.trans_le ?_)
    have herr := m.error 3 0.7 (by decide) ⟨by norm_num,by norm_num⟩
      ((hv hr).trans (by norm_num))
    push_cast at herr
    linarith only [ht,herr,hv hr]
  · intro hr
    refine (log_lt_log_iff hB (by norm_num)).mp (lt_of_le_of_lt ?_ log_targets.2)
    refine (m.below 3).trans ((upper_value m hr).trans ?_)
    have hh := (Rat.cast_le (K := ℝ)).mpr total_upper
    push_cast at hh
    linarith only [score_le hb ha upper, upper_arch hn h389, hh, budgets.2.2]

end BSDSpec.Taylor.Page.Score

namespace BSD.Common.EC

open BSDSpec.Taylor Page

private theorem row_allowed (E : EC ℚ) (p : Nat.Primes) :
    Score.Allowed p (E.ap p) (E.page.det p) := by
  rw [det,page_N]
  split_ifs with h
  · right
    refine ⟨rfl,?_⟩
    have htwo : E.degree p ≠ 2 := fun he => (E.degree_two p).mp he h
    rcases (show E.degree p = 0 ∨ E.degree p = 1 by
      have := E.degree_le p; omega) with he | he
    · simp [E.ap_of_zero he]
    · rcases E.ap_of_one he with h1|h1 <;> simp [h1]
  · left
    refine ⟨rfl,Nat.le_sqrt.mpr ?_⟩
    rw [← Int.ofNat_le]
    simpa [← sq] using (E.ap_sq_lt p).le

public theorem page_row (E : EC ℚ) [HalfPlane] (h : E.page.N ≤ 389) :
    E.page.Row :=
  Score.finish (E.page_moments (by decide)) E.conductor_pos h
    E.page_B_pos E.page_bounds E.row_allowed

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer

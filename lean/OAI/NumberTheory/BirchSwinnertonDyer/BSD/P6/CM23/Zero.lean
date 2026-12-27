module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.RankZero

/-!
Zero rank and Sha for T by the rank-zero calibration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open Interpolation Common

private theorem pos_t : 0 < Y.period := by
  rw [period_t]
  exact div_pos ((by norm_num : (0:ℝ) < 2/3).trans lower_e) (by positivity)

theorem rank_t : Y.rank = 0 := by
  apply rankZero.zero
  rw [center_t]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pos_t.ne')

theorem goal_t : Goal Y := rankZero.goal Y rank_t

theorem order_t : analyticOrderAt Y.entireL 1 = 0 := by
  rw [Y.analyticOrderAt_one,goal_t.1,rank_t,Nat.cast_zero]

theorem sha_t : Nat.card Y.Sha = 16 := by
  have g := goal_t.2
  rw [EC.leadingCoeff, goal_t.1, rank_t, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, center_t, B_t rank_t, norm_mul,
    Complex.norm_of_nonneg pos_t.le] at g
  norm_num at g
  have : (Nat.card Y.Sha : ℝ) = 16 := by
    apply mul_left_cancel₀ pos_t.ne'
    linarith
  exact_mod_cast this

theorem killed_t (c : Y.Sha) : 2 • c = 0 := t_killed rank_t sha_t c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

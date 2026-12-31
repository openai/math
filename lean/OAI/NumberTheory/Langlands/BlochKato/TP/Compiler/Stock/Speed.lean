module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative parameter choices for powered wallets

One speed parameter controls the mesh and binomial order.
All fixed problem constants are taken small compared to H. This avoids
quantifying asymptotic constants over unspecified ring inputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock

structure Speed where
  s : ℕ
  deep : 63 ≤ s

namespace Speed

variable (g : Speed)

/-- Mesh. The specification uses N for this. -/
def N : ℕ := 2 ^ g.s

/-- Binomial exponent. -/
def n : ℕ := g.N - 1

/-- Number of levels. -/
def H : ℝ := g.s + 1

/-- Pulse denominator. Binomial nodes will use 1/P of a unit as pivot. -/
def P : ℕ := g.N * (g.s + 1) ^ 5

def pulse : ℚ := 1 / g.P

/-- Driver shift allowance in mesh coordinates divided by mesh,
i.e., in actual shift units. -/
def err : ℝ := g.H ^ 2 / g.N

/-- Table spend to build a fixed expression, per unit of complexity. -/
def spend : ℝ := g.N * g.H ^ 3

/-- Table degree rate, per unit of complexity. -/
def degree : ℝ := g.H ^ 7

/-- Error constant D, token denominator M. -/
structure Frame (D : ℝ) (M : ℕ) : Prop where
  tol : 0 ≤ D
  tol_bound : D ≤ g.H
  large : g.N ^ 2 ≤ M
  pulse : g.P * (2*g.N) ∣ M
  root : g.n ∣ M

lemma n_size : g.n + 1 = 2 ^ g.s := Nat.sub_add_cancel (show 0 < 2^g.s by positivity)

lemma N_pos : 0 < g.N := pow_pos (by decide) _

lemma N_pos' : 0 < (g.N:ℝ) := Nat.cast_pos.mpr g.N_pos

lemma N_one : 1 ≤ (g.N:ℝ) := Nat.one_le_cast.mpr g.N_pos

lemma n_pos : 0 < g.n := by
  have : 1 < 2 ^ g.s := one_lt_pow₀ (by decide) (by have := g.deep; omega)
  have := g.n_size
  omega

lemma n_pos' : 0 < (g.n:ℝ) := Nat.cast_pos.mpr g.n_pos

lemma n_le : g.n ≤ g.N := Nat.sub_le _ _

lemma n_le' : (g.n:ℝ) ≤ g.N := Nat.cast_le.mpr g.n_le

lemma N_le : (g.N:ℝ) ≤ 2 * g.n := by
  have : g.n + 1 = g.N := g.n_size
  have := g.n_pos
  exact_mod_cast show g.N ≤ 2*g.n by omega

lemma deep' : 64 ≤ g.H := by
  unfold H
  linarith only [show (63:ℝ) ≤ g.s by exact_mod_cast g.deep]

lemma H_one : 1 ≤ g.H := le_trans (by norm_num) g.deep'
lemma H_pos : 0 < g.H := zero_lt_one.trans_le g.H_one

lemma H_sq : g.H ≤ g.H ^ 2 := by
  simpa only [pow_one] using pow_le_pow_right₀ g.H_one (by decide : 1 ≤ 2)

lemma P_eq : (g.P:ℝ) = g.N * g.H ^ 5 := by unfold P H; push_cast; rfl

lemma P_pos : 0 < g.P := Nat.mul_pos g.N_pos (by positivity)

lemma P_pos' : 0 < (g.P:ℝ) := Nat.cast_pos.mpr g.P_pos

lemma pulse_eq : (g.pulse:ℝ) = 1 / g.P := by unfold pulse; push_cast; rfl

lemma pulse_pos : 0 < g.pulse := one_div_pos.mpr (Nat.cast_pos.mpr g.P_pos)
lemma pulse_pos' : 0 < (g.pulse:ℝ) := Rat.cast_pos.mpr g.pulse_pos

lemma pulse_one : g.pulse ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one (Nat.one_le_cast.mpr g.P_pos) |>.trans_eq (one_div_one)

lemma pulse_le : (g.pulse:ℝ) ≤ 1 / g.N := by
  rw [g.pulse_eq,g.P_eq]
  exact one_div_le_one_div_of_le g.N_pos'
    (le_mul_of_one_le_right g.N_pos'.le (one_le_pow₀ g.H_one))

lemma err_nonneg : 0 ≤ g.err := div_nonneg (sq_nonneg _) g.N_pos'.le

lemma spend_many : 8 * (g.N * g.H) ≤ g.spend := by
  rw [mul_left_comm,spend]
  apply mul_le_mul_of_nonneg_left _ g.N_pos'.le
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (g.deep'.trans g.H_sq)) g.H_pos.le

lemma spend_deep : 512 ≤ g.spend :=
  le_trans (show (512:ℝ) ≤ 8 * (g.N * g.H) by
    linarith only [g.deep'.trans (le_mul_of_one_le_left g.H_pos.le g.N_one)]) g.spend_many

lemma spend_pos : 0 < g.spend := lt_of_lt_of_le (by norm_num) g.spend_deep

lemma degree_deep : 64 ≤ g.degree :=
  g.deep'.trans (by simpa only [degree,pow_one] using
    pow_le_pow_right₀ g.H_one (by decide : 1 ≤ 7))

lemma degree_pos : 0 < g.degree := lt_of_lt_of_le (by norm_num) g.degree_deep

variable {g} {D : ℝ} {M : ℕ}
lemma Frame.pos (h : g.Frame D M) : 0 < M := lt_of_lt_of_le (pow_pos g.N_pos _) h.large
lemma Frame.pos' (h : g.Frame D M) : 0 < (M:ℝ) := Nat.cast_pos.mpr h.pos

lemma Frame.tol_small (h : g.Frame D M) : (2*D+1)/g.N ≤ g.err := by
  apply div_le_div_of_nonneg_right _ g.N_pos'.le
  nlinarith only [g.deep', h.tol_bound]

lemma Frame.token_small (h : g.Frame D M) :
    (1 / M : ℝ) * (2 * g.N * g.H) ≤ g.err := by
  rw [one_div_mul_eq_div,err]
  apply (div_le_div_iff₀ h.pos' g.N_pos').mpr
  rw [show (2:ℝ) * g.N * g.H * g.N = (2*g.H)*(g.N:ℝ)^2 by ring]
  exact mul_le_mul (by nlinarith only [g.deep']) (by exact_mod_cast h.large)
    (sq_nonneg _) (sq_nonneg _)

end Speed
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock

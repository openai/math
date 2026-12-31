module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Slow weights

Indexed by k (dyadic scale 2^k); g grows faster than quasipolynomial
in scale, w absorbs a power of g at each step, and log w is subpower.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open scoped NNReal

def g (k : ℕ) : ℝ≥0 :=
  ⟨Real.exp (Real.exp (Real.sqrt k)), (Real.exp_pos _).le⟩

def w : ℕ → ℝ≥0
  | 0 => 1
  | k + 1 => w k * g (k+1)^4

lemma w_zero : w 0 = 1 := by rw [w]
lemma w_succ (k : ℕ) : w (k+1) = w k * g (k+1)^4 := by rw [w]

lemma one_le_g (k : ℕ) : 1 ≤ g k := Real.one_le_exp (Real.exp_pos _).le
lemma g_pos (k : ℕ) : 0 < g k := lt_of_lt_of_le one_pos (one_le_g k)
lemma g_mono : Monotone g := by
  intro j k h
  exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr h)))

lemma w_mono : Monotone w :=
  monotone_nat_of_le_succ (fun k => by
    rw [w_succ]
    exact le_mul_of_one_le_right' (one_le_pow₀ (one_le_g _)))

lemma one_le_w (k : ℕ) : 1 ≤ w k := w_zero ▸ w_mono (Nat.zero_le k)
lemma w_pos (k : ℕ) : 0 < w k := lt_of_lt_of_le one_pos (one_le_w k)

lemma log_g (k : ℕ) : Real.log (g k) = Real.exp (Real.sqrt k) :=
  Real.log_exp _

lemma log_w_le (k : ℕ) : Real.log (w k) ≤ 4 * k * Real.log (g k) := by
  induction k with
  | zero => simp [w_zero]
  | succ k ih =>
    rw [w_succ, NNReal.coe_mul, NNReal.coe_pow, Real.log_mul, Real.log_pow]
    · have h := Real.log_le_log (NNReal.coe_pos.mpr (g_pos k))
        (NNReal.coe_le_coe.mpr (g_mono (Nat.le_succ k)))
      push_cast
      nlinarith
    · exact (NNReal.coe_pos.mpr (w_pos _)).ne'
    · exact pow_ne_zero _ (NNReal.coe_pos.mpr (g_pos _)).ne'

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp

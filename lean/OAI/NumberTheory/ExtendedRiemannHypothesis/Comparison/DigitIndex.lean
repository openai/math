module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

/-!
# Digit index and precision

Scales use the integer parameter `b` in place of `m^ξ`, so no rounding
is needed for `N`. Precision and test depth as in a:digitprecision.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

variable {q : ℕ} {sa : ScaleParams}

/-- Cutoff for sharing, in digits. -/
def Primes.Scale.N (s : Scale q sa) : ℕ := s.m * s.b ^ 2

lemma Primes.Scale.m_le_N (s : Scale q sa) : s.m ≤ s.N :=
  Nat.le_mul_of_pos_right _ (pow_pos s.b_pos _)

lemma Primes.Scale.N_le (s : Scale q sa) : (s.N : ℝ) ≤ (s.m : ℝ) ^ 3 := by
  rw [Scale.N, Nat.cast_mul, Nat.cast_pow, pow_succ' _ 2]
  gcongr
  exact s.b_le_m

/-- Index of a digit between multiplicity (inclusive) and cutoff (exclusive). -/
@[ext]
structure Digit (s : Scale q sa) where
  j : ℕ
  ge : s.m ≤ j
  lt : j < s.N
  deriving DecidableEq

namespace Digit

variable {s : Scale q sa}

/-- Low digit (vs high). -/
def low (d : Digit s) : Prop := 2 * d.j < s.N

instance (d : Digit s) : Decidable d.low := inferInstanceAs (Decidable (_ < _))

/-- Base for precision. -/
def r (d : Digit s) : ℝ :=
  if d.low then (s.m : ℝ) ^ 5 else s.N - (d.j : ℝ) + Real.log s.m

/-- Precision. -/
def R (d : Digit s) : ℝ := d.r ^ 20

/-- Test depth. -/
def τ (d : Digit s) : ℝ := (d.r ^ 10)⁻¹

variable (d : Digit s)

instance : Finite (Digit s) := by
  let f (d : Digit s) : Fin s.N := ⟨d.j, d.lt⟩
  apply Finite.of_injective f
  intro i j hij
  exact Digit.ext (congrArg Fin.val hij)

-- Install a canonical Fintype to avoid instance diamonds downstream.
instance : Fintype (Digit s) := Fintype.ofFinite _

lemma r_low (h : d.low) : d.r = (s.m : ℝ) ^ 5 :=
  ite_eq_left h

lemma R_low (h : d.low) : d.R = (s.m : ℝ) ^ 100 := by
  rw [R, d.r_low h, ← pow_mul]

lemma r_high (h : ¬ d.low) : d.r = s.N - (d.j : ℝ) + Real.log s.m :=
  ite_eq_right h

lemma r_lower : 1 + Real.log s.m ≤ d.r := by
  by_cases h : d.low
  · rw [d.r_low h]
    have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
    calc
      _ ≤ (s.m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
      _ ≤ _ := le_self_pow₀ hm (by decide)
  · rw [d.r_high h]
    exact add_le_add_left
      (le_sub_iff_add_le.mpr (by rw [add_comm]; exact_mod_cast d.lt))
      _

lemma r_upper : d.r ≤ (s.m : ℝ) ^ 5 := by
  by_cases h : d.low
  · exact (d.r_low h).le
  rw [d.r_high h]
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  calc
    _ ≤ (s.N : ℝ) := by
      have : (s.m : ℝ) ≤ d.j := by exact_mod_cast d.ge
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm)]
    _ ≤ (s.m : ℝ) ^ 3 := s.N_le
    _ ≤ _ := pow_le_pow_right₀ hm (by decide)

lemma one_le_r : 1 ≤ d.r := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact (le_add_of_nonneg_right (Real.log_nonneg hm)).trans d.r_lower

lemma r_pos : 0 < d.r := zero_lt_one.trans_le d.one_le_r

lemma R_lower : (1 + Real.log s.m) ^ 20 ≤ d.R := by
  have hm : (1 : ℝ) ≤ s.m := by exact_mod_cast s.m_pos
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hm)) d.r_lower _

lemma R_upper : d.R ≤ (s.m : ℝ) ^ 100 := by
  rw [R, show (100 : ℕ) = 5 * 20 from rfl, pow_mul]
  exact pow_le_pow_left₀ d.r_pos.le d.r_upper _

lemma one_le_R : 1 ≤ d.R := one_le_pow₀ d.one_le_r

lemma R_pos : 0 < d.R := zero_lt_one.trans_le d.one_le_R

lemma one_le_log_R : 1 ≤ Real.log d.R := by
  -- `r ≥ 3/2`; already `r^3 > e`.
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have hlo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hr : (3 : ℝ) / 2 ≤ d.r := by
    linarith [Real.log_le_log (by norm_num) hm, d.r_lower]
  have hr' := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3/2 by norm_num)
  rw [R, Real.log_pow]
  norm_num
  linarith [Real.log_le_log (by norm_num) hr]

lemma τ_pos : 0 < d.τ := inv_pos.mpr (pow_pos d.r_pos _)

lemma τ_le_one : d.τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ d.one_le_r)

lemma τ_sq : d.τ ^ 2 = d.R⁻¹ := by
  rw [τ, inv_pow, ← pow_mul, R]

open Filter in
/-- Precision tends to infinity uniformly in the digit. -/
lemma eventually_R_ge (x : ℝ) : ∀ᶠ s in Scale.large q sa, ∀ d : Digit s, x ≤ d.R := by
  filter_upwards [(Real.tendsto_log_atTop.comp Scale.tendsto_m_real).eventually
    (eventually_ge_atTop x)] with s hs d
  calc
    _ ≤ Real.log s.m := hs
    _ ≤ d.r := (le_add_of_nonneg_left zero_le_one).trans d.r_lower
    _ ≤ d.R := le_self_pow₀ d.one_le_r (by decide : (20 : ℕ) ≠ 0)

end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis

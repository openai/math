module

public import Mathlib.Basic.Real.Basic

/-!
# Zoom-free gear parameters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

def gain (p : ℕ) : ℤ := 2 ^ (4*p)

def fuzz (p : ℕ) : ℝ := 2 ^ (3*p)

lemma fuzz_one_le (p : ℕ) : 1 ≤ fuzz p := one_le_pow₀ one_le_two

lemma fuzz_pos (p : ℕ) : 0 < fuzz p := one_pos.trans_le (fuzz_one_le p)

lemma gain_pos (p : ℕ) : 0 < gain p := pow_pos (by decide) _

lemma gain_dvd {p q : ℕ} (h : p ≤ q) : gain p ∣ gain q :=
  pow_dvd_pow _ (Nat.mul_le_mul_left _ h)

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Shared interface for estimates on primitive sums -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

structure PrimitiveSum (a b c : ℕ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  ab : a.Coprime b
  bc : b.Coprime c
  ac : a.Coprime c
  eqn : a = b+c ∨ b = a+c ∨ c = a+b

def Full (k n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → k ≤ n.factorization p

def logHt (a b c : ℕ) : ℝ := log (max a (max b c) : ℕ)

variable {a b c k m : ℕ}

lemma Full.mono (h : Full k a) (le : m ≤ k) : Full m a :=
  fun p hp hd => le.trans (h p hp hd)

lemma Full.pow (h : 0 < a) (k : ℕ) : Full k (a^k) := by
  intro p hp hd
  have ha := hp.dvd_of_dvd_pow hd
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact Nat.le_mul_of_pos_right k (hp.factorization_pos_of_dvd h.ne' ha)

namespace PrimitiveSum

lemma bac (h : PrimitiveSum a b c) : PrimitiveSum b a c :=
  ⟨h.b_pos, h.a_pos, h.c_pos, h.ab.symm, h.ac, h.bc, by have := h.eqn; omega⟩

lemma acb (h : PrimitiveSum a b c) : PrimitiveSum a c b :=
  ⟨h.a_pos, h.c_pos, h.b_pos, h.ac, h.bc.symm, h.ab, by have := h.eqn; omega⟩

lemma bca (h : PrimitiveSum a b c) : PrimitiveSum b c a := h.bac.acb
lemma cab (h : PrimitiveSum a b c) : PrimitiveSum c a b := h.acb.bac
lemma cba (h : PrimitiveSum a b c) : PrimitiveSum c b a := h.bca.bac

lemma a_le (h : PrimitiveSum a b c) : a ≤ b+c := by have := h.eqn; omega
lemma b_le (h : PrimitiveSum a b c) : b ≤ a+c := h.bac.a_le
lemma c_le (h : PrimitiveSum a b c) : c ≤ a+b := h.cab.a_le

lemma loga_le (h : PrimitiveSum a b c) : log a ≤ logHt a b c :=
  log_le_log (by exact_mod_cast h.a_pos) (by exact_mod_cast le_max_left a (max b c))

lemma logb_le (h : PrimitiveSum a b c) : log b ≤ logHt a b c :=
  log_le_log (by exact_mod_cast h.b_pos)
    (by exact_mod_cast (le_max_left b c).trans (le_max_right a _))

lemma logc_le (h : PrimitiveSum a b c) : log c ≤ logHt a b c :=
  log_le_log (by exact_mod_cast h.c_pos)
    (by exact_mod_cast (le_max_right b c).trans (le_max_right a _))

end PrimitiveSum

end OAI.NumberTheory.Beal

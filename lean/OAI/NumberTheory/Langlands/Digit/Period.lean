module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The canonical interval in log-frequency
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

variable (p : ℕ) [Fact p.Prime]

/-- Period (in log units). -/
abbrev logP (p : ℕ) : ℝ := Real.log p

lemma logP_pos : 0 < logP p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma exp_logP : Real.exp (logP p) = p :=
  Real.exp_log (by exact_mod_cast (Fact.out : p.Prime).pos)

/-- Canonical slit. Our variable u is log-frequency (negative log radius r). -/
def slit (p : ℕ) : Set ℝ := Set.Ioc (-logP p) 0

lemma exp_neg_bounds {u : ℝ} (hu : u ∈ slit p) :
    1 ≤ Real.exp (-u) ∧ Real.exp (-u) < p := by
  rw [← Real.exp_zero, ← exp_logP p, Real.exp_le_exp, Real.exp_lt_exp, neg_nonneg]
  exact ⟨hu.2, neg_lt.mp hu.1⟩

/-- Extend data from (a,a+logP] via a Frobenius action. The integer index is
positive for shifts toward larger radii (smaller u). -/
def unfoldFrom {X : Type*} (a : ℝ) (F : ℤ → X → X) (f : ℝ → X) (u : ℝ) : X :=
  F (-toIocDiv (logP_pos p) a u) (f (toIocMod (logP_pos p) a u))

variable {p} {X : Type*} {a u : ℝ} {F : ℤ → X → X} {f : ℝ → X}

lemma unfoldFrom_eq (n : ℤ) (hu : u + n • logP p ∈ Set.Ioc a (a + logP p)) :
    unfoldFrom p a F f u = F n (f (u + n • logP p)) := by
  have hdiv : toIocDiv (logP_pos p) a u = -n := by
    rwa [toIocDiv_eq_iff, neg_smul, sub_neg_eq_add]
  rw [unfoldFrom, ← self_sub_toIocDiv_zsmul, hdiv, neg_neg, neg_smul, sub_neg_eq_add]

lemma unfoldFrom_of_mem (hu : u ∈ Set.Ioc a (a + logP p)) (hF : ∀ x, F 0 x = x) :
    unfoldFrom p a F f u = f u := by
  rw [unfoldFrom_eq 0 (by simpa using hu), hF, zero_smul, add_zero]

lemma unfoldFrom_sub_zsmul (hF : ∀ m n x, F (m+n) x = F m (F n x)) (n : ℤ) :
    unfoldFrom p a F f (u - n • logP p) = F n (unfoldFrom p a F f u) := by
  rw [unfoldFrom, toIocMod_sub_zsmul, toIocDiv_sub_zsmul, neg_sub, sub_eq_add_neg, hF]
  rfl

end OAI.NumberTheory.Langlands.Digit

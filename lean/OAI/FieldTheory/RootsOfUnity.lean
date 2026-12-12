module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic

/-!
# Comparing roots with equal powers

Two nonzero complex numbers with the same nth power differ by a power of
a primitive nth root of unity.
-/

public noncomputable section
namespace OAI.FieldTheory
open Classical

/-- An exponent of `ζ` taking `x` to `y` by multiplication, when one exists. -/
def rootOffset (N : ℕ) (ζ x y : ℂ) : ZMod N :=
  if x = y then 0 else epsilon fun d : ZMod N => y = ζ ^ d.val * x

lemma rootOffset_self (N : ℕ) (ζ x : ℂ) : rootOffset N ζ x x = 0 := by
  simp [rootOffset]

lemma eq_rootOffset_pow_mul {N : ℕ} [NeZero N] {ζ x y : ℂ}
    (hζ : IsPrimitiveRoot ζ N) (hx : x ≠ 0) (he : x ^ N = y ^ N) :
    y = ζ ^ (rootOffset N ζ x y).val * x := by
  by_cases h : x = y
  · subst y; rw [rootOffset_self]; simp
  have ratio : (y / x) ^ N = 1 := by
    rw [div_pow, ← he, div_self (pow_ne_zero _ hx)]
  obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one ratio
  have ex : ∃ d : ZMod N, y = ζ ^ d.val * x :=
    ⟨i, by rw [ZMod.val_natCast_of_lt hi, he, div_mul_cancel₀ _ hx]⟩
  rw [rootOffset, ite_eq_right h]
  exact epsilon_spec ex

end OAI.FieldTheory

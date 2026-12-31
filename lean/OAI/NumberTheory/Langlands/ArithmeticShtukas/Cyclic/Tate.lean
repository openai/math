module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Rotation scalar
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

/-- In cyclic normalization, multiply raw rotation by this factor
where `d` is the dimension of the moved piece. -/
def tate (p d : ℕ) : ℂ := (Real.sqrt p : ℂ) ^ (-(d:ℤ))

lemma tate_zero (p) : tate p 0 = 1 := by simp [tate]

lemma tate_add (p a b) : tate p (a+b) = tate p a * tate p b := by
  simp only [tate, zpow_neg, zpow_natCast, pow_add, mul_inv]

lemma tate_shift {p a b : ℕ} (hp : 0 < p) {i : ℤ} (hi : 2 * i = (a:ℤ) - b) :
    tate p a * (p : ℂ) ^ i = tate p b := by
  let z := (Real.sqrt p : ℂ)
  have hn : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs : z ^ (2:ℤ) = p := by
    rw [zpow_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  change z ^ _ * _ = z ^ _
  rw [← hs, ← zpow_mul, ← zpow_add₀ hn]
  congr 1
  omega


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

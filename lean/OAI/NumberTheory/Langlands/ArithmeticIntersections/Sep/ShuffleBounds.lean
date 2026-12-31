module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.PNat.Basic
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Weak-integrality and archimedean size bounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Topology

/-- Exponential or subexponential. -/
inductive GrowthRate
| fast
| slow

/-- Bound on log-size. -/
structure LogBD (r : GrowthRate) (h : ℕ+ → ℝ) : Prop where
  nonneg (K) : 0 ≤ h K
  linear : ∃ C : ℝ, ∀ K, h K ≤ C * K.val
  tendsto : r = .slow → Tendsto (fun K => h K / (K.val : ℝ)) atTop (𝓝 0)

/-- Polynomial size. -/
def SizeBD (i : ℕ+ → Type) : Prop :=
  ∃ a : ℕ, ∀ K, Nat.card (i K) ≤ (K.val + 1) ^ a

/-- Matrix family with a common denominator and controlled archimedean growth. -/
structure MatBD {F : Type} [Field F] {i j : ℕ+ → Type}
    (r : GrowthRate) (M : ∀ K, Matrix (i K) (j K) F) : Prop where
  denom : ∃ d : ℕ+, ∀ K a b, IsIntegral ℤ ((d.val : F) * M K a b)
  arch : ∃ h, LogBD r h ∧ ∀ K (σ : F →+* ℂ) a b, ‖σ (M K a b)‖ ≤ Real.exp (h K)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

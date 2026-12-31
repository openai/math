module

public import OAI.NumberTheory.Langlands.PolarBasic

/-!
# Purity bridge from product score response
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C}

/-- Twist charts on a path between any two charts (both endpoints up to shift).
This wraps the approximate product-subgradient estimate in the form needed. -/
def HasBridge (V : H.Volume) : Prop :=
  ∀ {A} (x y : H A), ∃ (z : ℝ → H A) (u v : ℝ),
    (∃ s, V.W.Iso (z u) (.refl _) (H.shift x s)) ∧
    (∃ s, V.W.Iso (z v) (.refl _) (H.shift y s)) ∧
    ∀ (q : ℝ) (k : ℕ), ∃ p ∈ Set.Icc (0 : ℝ) 1,
      let n : ℝ := 2 ^ k
      ∀ (a d : ℝ), 0 ≤ d → ∃ T : H (A.sq k),
        a * (n*p) - d * Real.sqrt n ≤ V.v T (.refl _) - n * V.v (z q) (.refl _) ∧
        ∀ (r b : ℝ), (∀ t, a*t - d*|t - n*p| ≤ (q-r)*t + b) →
          V.W T (aid _) (H.shift (H.sq (z r) k) b)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Pixel: clock observables with a uniform growth & Lipschitz bound

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Quantitative class of scalar observables. Both left and right displacements,
for flexibility in which endpoint pays the fee. -/
structure Readable (l : LieQuotient K) (C : ℝ) (α : TimeGroup K → ℝ) : Prop where
  one_le : 1 ≤ C
  continuous : Continuous α
  bound (x : TimeGroup K) : |α x| ≤ C * Real.exp (C * |x.1.toAdd|)
  lip (x y : TimeGroup K) (X : LieAlg l.G)
    (h : l.proj (x.2⁻¹ * y.2) = LieAlg.exp X ∨ l.proj (y.2 * x.2⁻¹) = LieAlg.exp X) :
    |α x - α y| ≤ C * Real.exp (C * max |x.1.toAdd| |y.1.toAdd|) *
      (|x.1.toAdd - y.1.toAdd| + ‖X‖)

/-- Flat through 0.9, zero outside ±1.1. -/
def cuff (s : ℝ) : ℝ := min 1 (max 0 (5 * (11/10 - |s|)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

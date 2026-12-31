module

public import OAI.NumberTheory.Langlands.Score.Bounds

/-! # Finite-step clipping -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

/-- A finite-step score obtained by a monotone change of values,
as in approximating a heat source by bounded finite heat. -/
structure Trim {E : Type} [CompleteLattice E] [Ranked E]
    (x y : Score2 E) : Prop where
  step : y.FiniteStep
  cut : ∃ φ hφ, y.toScore = x.toScore.map φ hφ

end OAI.NumberTheory.Langlands.BlochKato

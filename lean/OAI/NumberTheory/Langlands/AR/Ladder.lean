module

public import OAI.NumberTheory.Langlands.AR.Passive

/-!
# Stationary passive tower data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

structure Ladder {I : Type} (n : I → ℝ) (Ω : Type) where
  R : ℕ → AR n
  clock : ∀ i, (R i).Stationary
  step : ∀ i, Passive Ω (R i) (R (i+1))

structure Ladder.Good {I Ω : Type} {n : I → ℝ} (Z : Ladder n Ω) (L : Panel.Law Ω) : Prop where
  flat i : (Z.R i).Flat
  tower : Tower Z.R Z.clock Z.step L

end OAI.NumberTheory.Langlands.AR

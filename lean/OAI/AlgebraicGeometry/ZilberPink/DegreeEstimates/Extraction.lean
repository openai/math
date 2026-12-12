module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.LocalEstimates
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard

/-!
# The extraction input
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

def Extracts (T : Tile) : Prop :=
  ∃ (X : AffineSystem (T.ipow 1)) (e : TensorExpr),
    X.Good ∧ X.HasTate ∧ Tuned T X ∧ MumfordTate.HasDetector X e ∧
    ∀ᵂ M, ∀ n : ★ ℕ, Standard n → ∃ m : ★ ℕ, Standard m ∧ ☆(Goal T X e n m)

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

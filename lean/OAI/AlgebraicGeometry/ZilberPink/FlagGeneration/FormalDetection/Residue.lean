module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonDiagram

/-!
# Projective compatibility of residue endomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix

open Availability Function

variable {R : Diagram}
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Representing a residue by a single rational matrix. We need only projective
equalities for comparison and arithmetic. -/
structure ResidueCompatibility (X : ComparisonFamily R I) (C : Matrix I I R.K) (N : Matrix I I ℚ) : Prop where
  compare (p) : ∃ t : R.C, t ≠ 0 ∧
    (X.P p).val * C.map (R.σ p) = t • (N.map (Rat.castHom R.C) * (X.P p).val)
  act (p) :
    (X.H p).val * N.map (Rat.castHom R.C) =
      (2 : R.C)⁻¹ • (N.map (Rat.castHom R.C) * (X.H p).val)
  spin (p τ) : Commute (X.spin p τ).val (N.map (Rat.castHom R.C))
  move (p) : ∃ t : R.D, t ≠ 0 ∧ ∀ n,
    (X.move p n).val * N.map (Rat.castHom R.D) =
      t • (N.map (Rat.castHom R.D) * (X.move p n).val)
  spin_sub (p τ) :
    ∃ A, (X.spin p τ).val - 1 = N.map (Rat.castHom R.C) * A
  move_sub (p n m) :
    ∃ A, (X.move p n).val - (X.move p m).val = N.map (Rat.castHom R.D) * A

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

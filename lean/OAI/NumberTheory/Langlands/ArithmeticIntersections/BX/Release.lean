module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Plus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Portable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Readings
public import OAI.NumberTheory.Langlands.Base.Regular

/-! # The BX edition and Jensen certificate -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower} {C : GField → ℝ} {u : Basis}

abbrev Edition.jury (P : Edition B T C u) : Marking B :=
  literal P.archive ⊔ P.physical.marking ⊔ (⨆ o, (P.ordinary o).marking)

/-- The selected systems are present with Jensen certificate.
The same `P.jury`, joint by validity, covers all the indicated
ordinary and physical motions. -/
structure Edition.Release (P : Edition B T C u) : Prop extends P.Valid where
  divisions (o) : (P.ordinary o).Plus
  portable : P.physical.system.Correct
  ordinary_moves (o) : (P.ordinary o).PrintedMoves P.jury
  physical_moves : P.physical.system.PrintedMoves P.jury

def Publication : Prop :=
  ∃ C : GField → ℝ, (∀ F, 0 ≤ C F) ∧
    ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis),
      ∃ P : Edition B T C u, P.Release

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

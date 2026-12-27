module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Draw

/-! # Mobile estimates implication

For the arithmetic palette system, pass from generic to full exactness.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Swatch

open _root_.CategoryTheory CategoryTheory Limits Rect P3.Vol

theorem criterion {p : Site} {M : Type} [Finite M] (W : Swatch p M) (B : Basin)
    (generic : ∃ b, ∀ j, QForm.rank ((W.system B).hw B.R.stock b j) = 0)
    (path : (W.system B).PathCondition) :
    ∀ b j, IsZero ((W.system B).hw B.R.stock b j) := by
  exact Motion.swatch_zero W B generic path

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Swatch

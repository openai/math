module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.GradeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.DegreeWide

/-!
# Grade properties: public API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat H

variable {A : Arith}

namespace Tape

variable [Shifts A] [H.Good A]

/-- The induced generic cut on a successive quotient, with rationality,
rank and degree formulas, and exact compatibility even at the saturated level. -/
theorem Core.inducedOK {T : Tape A} [T.Good] {F : Level} {X : A.C} [Neutral X]
    {s : Cut X} (hs : T.Core F s) (rs : Rational s)
    {p q : Profile} {w : ℝ}
    (hp : p.Regular F) (hq : q.Regular F) (pq : p ≤ q) (hw : q.mu < w) :
    T.InducedOK F w p q s := by
  exact inducedOK_impl hs rs hp hq pq hw

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

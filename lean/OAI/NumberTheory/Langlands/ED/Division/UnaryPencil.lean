module

public import OAI.NumberTheory.Langlands.ED.Row

/-!
# One unary telescope lemma
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Division

variable [Division]

/-- Spanning at width 9 by sections at width 7 and the elementary square pencil. -/
class UnaryPencil : Prop where
  span (f : Arrow 0 (Width.diag (fun _ : Unit => 9))) :
    ∃ g h, f = comp (sqS 0 1) g + comp (sqT 0 1) h

end OAI.NumberTheory.Langlands.ED.Division

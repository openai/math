module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-! # Spanning places: all quizzes, all scales -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog

variable [LMS.CompletionTheory.{0}]

/-- A place spans if it handles all quizzes, all scales, with neutral rows. -/
def Spans (c : Catalog) {R : Arith} (v : R.Place) : Prop :=
  ∀ i h, 0 < h → ∃ A : Row R.B, A.bdl.Neutral ∧ A.dim = 1 ∧ (c.parcel i).Won v.system A h

def Open (c : Catalog) (R : Arith) : Prop :=
  ∃ v : R.Place, c.Spans v

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog

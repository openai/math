module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Hull
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Joint marking closure under hull
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

theorem hullAPI : HullAPI where
  jointAt h := by
    intro e S U hU
    exact (h e hU).of_markOn hU.isOpen fun hx => Rack.Word.markOn hx (h e hU).reg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

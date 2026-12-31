module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.HighTest
import OAI.NumberTheory.Langlands.Study.LineFacts
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Line closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem withLine : WithLine := by
  refine ⟨fun p => ⟨Study.line _, ⟨(Study.lineFacts _).admissible, isOpen_univ, ?_⟩,
    Study.line_regOn_id⟩⟩
  rw [Study.line_region]

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.HighTest
import OAI.NumberTheory.Langlands.Study.LineFacts
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Tilt study on the full line
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

theorem withLine : WithLine where
  study _ :=
    ⟨Study.line _, ⟨(Study.lineFacts _).admissible,isOpen_univ,fun _ hx => hx⟩,
      Study.line_regOn_id⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

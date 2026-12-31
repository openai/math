module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Comparison
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Amplify
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Settlement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.HelpersProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Close
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-! Closure for Paper 1 price interpolation. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

theorem billInterpolation : BillInterpolation := by
  have := Literal.helpers
  have := settlement
  have := amplifier
  exact ⟨fun tune study o i hb _ _ price =>
    Bill.comparison_rule tune hb o i price study⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

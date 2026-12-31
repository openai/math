module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.LoanAPI.LoanAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Loan.ExistProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SharedClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.MultiClosure

/-! # Loan closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

public theorem loanAPI [LMS.CompletionTheory.{0}] : LoanAPI := by
  have := multiScheduleAPI
  exact Loan.makes spine

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

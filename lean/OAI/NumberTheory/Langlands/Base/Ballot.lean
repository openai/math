module

public import OAI.NumberTheory.Langlands.Ballot
import OAI.NumberTheory.Langlands.Base.BallotProof
import OAI.NumberTheory.Langlands.LMS.Close
import OAI.NumberTheory.Langlands.LMS.RevalueClosure
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI.QevalClose

/-! BallotAPI closure. -/

public section
namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections

theorem BallotAPI.proved : BallotAPI := by
  have := LMS.completionTheory.{0}
  have : QevalAPI := QevalAPI.proved
  exact ballotAPI

theorem VoteAPI.proved : VoteAPI := @BallotAPI.vote BallotAPI.proved

end OAI.NumberTheory.Langlands.Base

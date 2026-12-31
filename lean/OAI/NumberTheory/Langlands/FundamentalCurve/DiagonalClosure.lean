module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HingeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalInsertion
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.Base.Ballot
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.NeedleProof
import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower

attribute [local instance]
  HaveContact.proved
  HaveRestoration.proved
  LevelSourceAPI.proved
  TowerCompletionAPI.proved
  Base.BallotAPI.proved
  TransitionAPI.proved
  GoodModelAPI.proved
  BaseFormCompleteAPI.proved

theorem DiagonalInsertionAPI.proved : DiagonalInsertionAPI := by
  exact diagonal_of (fun _ => Needle.proved)

theorem HingeAPI.proved : HingeAPI := by
  have := InsertionAPI.proved
  exact hinge_of (fun _ => Needle.proved)

theorem DiagonalAPI.proved : DiagonalAPI := by
  exact HingeAPI.proved.diagonal

end OAI.NumberTheory.Langlands.FundamentalCurve

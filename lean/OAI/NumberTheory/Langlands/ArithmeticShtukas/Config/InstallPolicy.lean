module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.PicardHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FieldBook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AuthenticPolicy.FullPolicy
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Picard
import OAI.NumberTheory.Langlands.ArithmeticShtukas.FieldBook.FieldClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.WeilPolicy
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants

/-! Tower kit and authentic level policy. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve

theorem Config.installPolicy {F : Type} [Field F] [NumberField F] [HaveStabilizers] (g : Config F)
    {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval] (T : Tower B) [T.Valid]
    {P : Prop}
    (consume : ∀ [ProductLawsAPI] [SecantAPI] [HaveSC] [HavePicard] [FieldBook]
      [LevelPolicy T.K] [AuthenticPolicy g T.K], P) :
    P := by
  have := haveSC
  have := havePicard
  have := FieldBook.proved
  have := FieldBook.donor T
  have := FieldBook.hushing T
  obtain ⟨_, _⟩ := exists_authentic g T.K
  have := ProductLawsAPI.proved
  have := SecantAPI.proved
  exact consume

end OAI.NumberTheory.Langlands.ArithmeticShtukas

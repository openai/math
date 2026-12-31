module

public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.AuthenticPolicy.FullPolicy
public import OAI.NumberTheory.Langlands.Absorption
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-!
# Encore: horizontal forecasts from headlining
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

class EncoreAPI : Prop where
  sanctioned
    [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
    {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.Grouping] [B.R.GroupingEval]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] [T.ProductLaws]
    [HasPicard T.K] [Picard T.K] [Absorption T.K] [ScopeAPI T] [Hushing T] [LevelPolicy T.K]
    {F : Type} [Field F] [NumberField F]
    {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    {f : Festival B P R} (g : Config F) [AuthenticPolicy g T.K] :
    (∃ n, g.split = P.K n) → f.Headliner → Sanctioned T f g

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

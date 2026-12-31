module

public import OAI.NumberTheory.Langlands.Picard
public import OAI.NumberTheory.Langlands.Absorption
public import OAI.NumberTheory.Langlands.DonorLaws
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PlacementAPI.Placement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hushing
public import OAI.NumberTheory.Langlands.Stabilizers

/-! All donor inputs -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open FundamentalCurve GlobalLanglandsGroup

class FieldBook : Prop where
  absorption {B : Base} [B.Valid] (T : Tower B) [T.Valid] : Absorption T.K
  donor {B : Base} [B.Valid] (T : Tower B) [T.Valid] : DonorLaws T.K
  scope {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]
    (T : Tower B) [T.Valid] : ScopeAPI T
  placement [HaveStabilizers] {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]
    (T : Tower B) [T.Valid] : PlacementAPI T
  hushing [HaveStabilizers] {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]
    (T : Tower B) [T.Valid] [HasPicard T.K] [PicardFinite T.K] : Hushing T

end OAI.NumberTheory.Langlands.ArithmeticShtukas

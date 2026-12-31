module

public import OAI.NumberTheory.Langlands.Cover
public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.CocycleBasic

/-!
# Continuation output for levels

Statement to be provided by the continuation block.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections
open scoped Ac

/-- Scalar cocycles split in covers. -/
class ContinuationCoverAPI : Prop where
  continuation (B : Base) [B.Valid] [B.R.NeutralTensor] {G : Type} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    (X : B.R.N) (p : B.R.wires.Label (X ⊗ₒ X) G) :
    B.R.wires.IsCocycle X p → B.D.sub.HasLabel p →
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H)
      (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : IsCompactLie H)
      (D : B.R.wires.SubRightAct (TimeGroup H)) (m : B.R.wires.Label X G),
      IsCover B D ∧ B.R.wires.Splits X p m ∧ D.sub.HasLabel m

end OAI.NumberTheory.Langlands.FundamentalCurve

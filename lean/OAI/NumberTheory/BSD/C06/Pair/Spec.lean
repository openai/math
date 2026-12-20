module

public import OAI.NumberTheory.BSD.C06.Marked.Spec
public import OAI.NumberTheory.BSD.C05.GeoMark.Defs
public import OAI.NumberTheory.BSD.C06.Frame.Input
public import OAI.NumberTheory.BSD.C06.RankStage

@[expose] public section
namespace OAI.NumberTheory.BSD.C06.Pair

open RankCircuits.EC (Geo)

class Theorem [RFClosed] : Prop where
  build (E : Geo) (S : ArithSys)
    (dense : S.A.Dense) (trim : S.A.Trimmed)
    (marked : ∀ c, Marked S auxCurve (geoMarkAlg E c)) :
    ∃ T : ArithSys, Nonempty (S.Ext T) ∧ T.A.Dense ∧ T.A.Trimmed ∧ Frame.Input E T.rankStage

end OAI.NumberTheory.BSD.C06.Pair

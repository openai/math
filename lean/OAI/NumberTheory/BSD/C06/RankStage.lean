module

public import OAI.NumberTheory.BSD.C06.Orient.RankStage
public import OAI.NumberTheory.BSD.Central.Arith.Ext
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open ShaFiniteness C06

/-- Bundle neutral category as a rank stage. -/
abbrev AC.KLin.rankStage {A : AC} [A.Tensor] [A.Ntensor] [A.Scalable]
    (k : A.KLin Kalg) : RankStage where
  C := A.N
  k := k.N
  realize r hr :=
    let s := A.scaler r hr
    ⟨s.U.nobj s.neutral_U, s.rank_U⟩

/-- Rank stage of an arithmetic system. -/
abbrev ArithSys.rankStage (S : ArithSys) : RankStage :=
  S.k.rankStage

/-- Rank-stage map of an extension of arithmetic systems. -/
abbrev ArithSys.Ext.rankMap {S T : ArithSys} (e : S.Ext T) :
    S.rankStage.Map T.rankStage where
  F := e.F.N
  linear := e.linear.N

end OAI.NumberTheory.BSD

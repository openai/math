module

public import OAI.NumberTheory.BSD.Central.Arith.Ext
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
public import OAI.NumberTheory.BSD.C06.Match.Syn
public import OAI.NumberTheory.BSD.C04.RLim.Basic
public import OAI.NumberTheory.BSD.C06.Match.Wire
public import OAI.NumberTheory.BSD.C06.Split.Wire

public section

namespace OAI.NumberTheory.BSD.ArithSys
open ShaFiniteness Stage C06.Match

class MatchAPI : Prop where
  descends (S : ArithSys) [S.A.Dense] [S.A.Trimmed] :
    ∃ T : ArithSys, T.A.Dense ∧ T.A.Trimmed ∧ ∃ e : S.Ext T, e.F.N.Descends
  mapsSplit (S : ArithSys) [S.A.Dense] [S.A.Trimmed] (K : Type)
    [Group K] [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace.MetrizableSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] :
    ∃ T : ArithSys, T.A.Dense ∧ T.A.Trimmed ∧ ∃ e : S.Ext T, e.F.N.MapsSplit K
  neutralLimit (S : ArithSys) [S.A.Dense] [S.A.Trimmed] (u : Ultrafilter ℕ) [UFree u] :
    ∃ T : ArithSys, T.A.Dense ∧ T.A.Trimmed ∧ ∃ e : S.Ext T,
      ∃ l : Syn u (fun _ => AddFun.id S.A.N) e.F.N,
        l.P.Linear (fun _ => S.k.N.toScalars) T.k.N.toScalars

end OAI.NumberTheory.BSD.ArithSys

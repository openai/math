module
public import OAI.NumberTheory.BSD.Central.Arith.Ext
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.Central.UltraSplit.Core
public import OAI.NumberTheory.BSD.C08.Split.IsUnitary
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

public section

namespace OAI.NumberTheory.BSD.C08.Split

class UltraSplitGap : Prop where
  exists_ultraSplit
    (S : ArithSys) [S.A.Dense] [S.A.Trimmed]
    (K : Type) [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K]
    (hK : IsUnitary K) :
    ∃ (T : ArithSys) (_ : T.A.Dense) (_ : T.A.Trimmed) (e : S.Ext T),
      e.F.N.UltraSplit K

end OAI.NumberTheory.BSD.C08.Split

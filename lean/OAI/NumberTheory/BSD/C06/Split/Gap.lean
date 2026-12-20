module

public import OAI.NumberTheory.BSD.C06.Match.Site
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.C06.Split.Wire

public section

namespace OAI.NumberTheory.BSD.C06.Split

class Gap : Prop where
  exists_mapsSplit (S : AC.Site) (K : Type)
      [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [TopologicalSpace.MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :
    ∃ f : S.Ext, f.T.A.TorsionComplete ∧ f.F.N.MapsSplit K

end OAI.NumberTheory.BSD.C06.Split

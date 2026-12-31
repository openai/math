module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Exhibits
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.MotionProjection

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio

class ExhibitAPI : Prop where
  exhibits {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
    [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid]
    {S : Stage K} : S.Ready → S.Exhibits

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

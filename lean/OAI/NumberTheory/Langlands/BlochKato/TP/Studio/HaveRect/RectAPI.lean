module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Jacket
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Jaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TestAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Feasible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid

/-!
# Rectangular theorem family

Central claim: the `signed` field, i.e. signed-null extensions including
arrow universality and vertical exactness.

Consumers needing only one of these statements on one group, consider taking
the conclusion as a parameter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

class HaveRect : Prop where
  jaw (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] : JawAPI K
  test (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] : TestAPI K
  signed {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    (P : Packets K) (R : Rates K) [R.Valid] :
    P.Feasible R → SignedAPI P R.catalog.pulse

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.Impl.TopGroupImpl

/-!
# Topological group of points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic

open TopologicalSpace

variable {R : Type} [CommRing R] (G : GS R)

section

variable {T : Type} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
  [IsLocalRing T] [IsOpenUnits T] (f : R →+* T)

theorem topGroup : IsTopologicalAddGroup (G.pt f) := by
  exact Impl.topGroup (G.bc f)

variable [T2Space T]

theorem hausdorff : T2Space (G.pt f) := by
  exact Impl.hausdorff (G.bc f)

theorem locallyCompact [(G.bc f).LocallyFiniteType] [LocallyCompactSpace T] :
    LocallyCompactSpace (G.pt f) := by
  exact Impl.locallyCompact (G.bc f)

theorem totallyDisconnected [(G.bc f).LocallyFiniteType]
    [LocallyCompactSpace T] [TotallyDisconnectedSpace T] :
    TotallyDisconnectedSpace (G.pt f) := by
  exact Impl.totallyDisconnected (G.bc f)

variable [(G.bc f).FiniteType]

theorem sigmaCompact [SigmaCompactSpace T] : SigmaCompactSpace (G.pt f) := by
  exact Impl.sigmaCompact (G.bc f)

theorem secondCountable [SecondCountableTopology T] :
    SecondCountableTopology (G.pt f) := by
  exact Impl.secondCountable (G.bc f)

theorem compactRing [CompactSpace T] : CompactSpace (G.pt f) := by
  exact Impl.compactRing (G.bc f)

end

theorem compactAV {K : Type} [NontriviallyNormedField K] [ProperSpace K]
    (f : R →+* K) [(G.bc f).IsAV] : CompactSpace (G.pt f) := by
  exact Impl.compactAV (G.bc f)

attribute [scoped instance] topGroup hausdorff locallyCompact totallyDisconnected
  sigmaCompact secondCountable compactRing compactAV

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic

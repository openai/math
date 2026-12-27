module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology

/-!
# Implementation: topological group
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace BSD.Common.Analytic.Impl

section

variable {T : Type} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
  [IsLocalRing T] [IsOpenUnits T] (G : GS T)
local notation "ι" => RingHom.id T

theorem topGroup : IsTopologicalAddGroup (G.pt ι) where
  continuous_add := ((G.prodFst G + G.prodSnd G).continuous_app ι).comp
    (G.prodHomeo G ι).symm.continuous
  continuous_neg := (-𝟙 G).continuous_app ι

variable [T2Space T]

theorem hausdorff : T2Space (G.pt ι) := by
  have := topGroup G
  have : T1Space (G.pt ι) := G.space.t1Space_pt ι
  infer_instance

section
omit [TopologicalSpace T] [IsTopologicalRing T] [IsLocalRing T] [IsOpenUnits T] [T2Space T]

theorem lft [G.LocallyFiniteType] : LocallyOfFiniteType G.space.scheme.hom :=
  inferInstanceAs (LocallyOfFiniteType G.scheme.hom)

theorem qc [G.FiniteType] : QuasiCompact G.space.scheme.hom :=
  inferInstanceAs (QuasiCompact G.scheme.hom)

end

attribute [local instance] lft qc

theorem locallyCompact [G.LocallyFiniteType] [LocallyCompactSpace T] :
    LocallyCompactSpace (G.pt ι) :=
  G.space.locallyCompact_pt ι

theorem totallyDisconnected [G.LocallyFiniteType] [LocallyCompactSpace T]
    [TotallyDisconnectedSpace T] : TotallyDisconnectedSpace (G.pt ι) := by
  have : T2Space (G.space.pt ι) := hausdorff G
  exact G.space.totallyDisconnected_pt ι

variable [G.FiniteType]

theorem sigmaCompact [SigmaCompactSpace T] : SigmaCompactSpace (G.pt ι) :=
  G.space.sigmaCompact_pt ι

theorem secondCountable [SecondCountableTopology T] : SecondCountableTopology (G.pt ι) :=
  G.space.secondCountable_pt ι

theorem compactRing [CompactSpace T] : CompactSpace (G.pt ι) :=
  G.space.compactSpace_pt ι

end

theorem compactAV {K : Type} [NontriviallyNormedField K] [ProperSpace K]
    (G : GS K) [G.IsAV] : CompactSpace (G.pt (.id K)) := by
  have : IsProper G.space.scheme.hom := inferInstanceAs (IsProper G.scheme.hom)
  exact G.space.compactSpace_pt_of_universallyClosed _

end BSD.Common.Analytic.Impl

end OAI.NumberTheory.BirchSwinnertonDyer

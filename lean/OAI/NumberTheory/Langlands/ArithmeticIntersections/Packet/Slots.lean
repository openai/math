module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotBase
public import OAI.NumberTheory.Langlands.PPHom

/-!
# Packet slot data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- All slots on all parent packets. Use normalized rank-one coordinates
as in `UnitMDS`; each parent packet repeats its slot across `p.width` axes. -/
@[ext]
structure Slots (G ι : Type) [TopologicalSpace G] [MeasurableSpace G] (S : PP Mat) where
  core : Pack → MP G ι → S.pred Mat.one

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S T : PP Mat}

/-- Restrict along an epoch map. -/
def reindex {κ : Type} (A : Slots G ι S) (σ : κ → ι) : Slots G κ S :=
  ⟨fun p f => A.core p (f.mapDomain σ)⟩

theorem core_reindex {κ : Type} (A : Slots G ι S) (σ : κ → ι) (p) (f) :
    (A.reindex σ).core p f = A.core p (f.mapDomain σ) := rfl

/-- Transport along a PP hom. -/
def map (A : Slots G ι S) (e : S.Hom T) : Slots G ι T :=
  ⟨fun p f => e (A.core p f)⟩

theorem core_map (A : Slots G ι S) (e : S.Hom T) (p) (f) :
    (A.map e).core p f = e (A.core p f) := rfl

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

abbrev MDS {S : RankPP Mat} (A : Slots G ι S) : Prop :=
  UnitMDS S A.core

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

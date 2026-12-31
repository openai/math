module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.LensApply
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakDLOVia
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PowerClosure

/-!
# Availability lemma

The full-stabilization slots meet Seams.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

attribute [local instance] power weakDLOVia stabilization

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {K : WordKit}

/-- A system satisfying Seams on full stabilization, whose high
levels (≥2) use precisely placed slots of the new station. -/
theorem Station.seams {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (B : Station G ι K) (m : B.MDS) (T : K.Stabilization) (h : B.Indisc T) :
    ∃ A : Slots G ι T.space, A.Seams ∧
      ∀ (p : Pack), 2 ≤ p.level → ∀ x, A.core p x = B.placed T p x := by
  -- As in StationClosure
  let F := B.forum T m
  have hw := B.weak_forum T m
  have hi : F.Indisc := B.indisc_forum T m h
  have hs : F.slots.Seams :=
    (Stabilization.priced (F.stage (WeakDLO.strong F hw hi)) hi).seams
  exact ⟨_, hs, fun p hp => B.slot_forum_high T m p hp⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

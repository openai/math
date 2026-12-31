module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakEnergy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bloom.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TinyAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.ForumPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StageSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceULClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheoryClosure

/-!
# Energy for Forums: assembly modulo Bloom, Certification, TinyBumps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

theorem Forum.strong [T2Space G] [SecondCountableTopology G] [Bloom]
    {S : Space} (T : Forum G ℝ S) (hw : T.Weak) (hi : T.Indisc) : T.Strong := by
  have := satTheory
  obtain ⟨R, ⟨Q⟩⟩ := S.exists_diag_omega
  exact T.strong_of_ul Q (Bloom.strong (T.ul Q) (T.ul_weak _ hw)
    (T.ul_indisc _ hi) (T.ul_sat _))

theorem weakEnergy [Bloom] [Certification] [TinyBumps] : WeakEnergy := by
  refine ⟨fun T => T.strong, ?_⟩
  intro G _ _ _ _ _ _ _ _ S T hw hi
  let T' := T.stage (T.strong hw hi)
  obtain ⟨h, E, he, c⟩ := Certification.certify T' hi
  exact ⟨h, E, he.toHasHeightLaw, he.cost_eq,
    he.isEnergy (TinyBumps.exists_tiny T' hi he), c⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

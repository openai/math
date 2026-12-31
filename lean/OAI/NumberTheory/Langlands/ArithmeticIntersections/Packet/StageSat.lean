module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Certificate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForumUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeamsMap

/-!
# Saturating a stage or forum
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable {ι I : Type} [LinearOrder ι] {S R : Space} {U : UFrame I}

theorem Space.exists_diag_omega [Space.ULExists] (S : Space) :
    ∃ R, Nonempty (Space.UL UFrame.omega (fun _ => S) R) := by
  apply Space.exists_ul
  rw [Cardinal.mk_nat]
  exact Cardinal.aleph0_lt_continuum.le

variable [RankQuotients.{0}]

theorem Forum.ul_sat [SatTheory] [U.CI] (T : Forum G ι S)
    (Q : Space.UL U (fun _ => S) R) :
    GaugeSat R (range (T.ul Q).gauge) :=
  Q.gaugeSat.mono (range_subset_iff.mpr fun i => ⟨fun _ => T.gauge i, rfl⟩)

namespace Stage

variable (T : Stage G ι S) (Q : Space.UL U (fun _ => S) R)

theorem ul_sat [SatTheory] [U.CI] : GaugeSat R (range (T.ul Q).gauge) :=
  T.forum.ul_sat _

theorem ul_number : (T.ul Q).slots.number = T.slots.number :=
  T.slots.number_map Q.diagEmb

theorem energized_ul {h : ℝ → Profile G → ℝ≥0∞} {E} :
    (T.ul Q).Energized h E ↔ T.Energized h E := by
  constructor
  · intro g
    refine ⟨g.toHasHeightLaw, fun i p b hb f => ?_⟩
    simpa only [ul_slot, ul_gauge, Q.gauge_diag] using g.cost_eq i p b hb f
  · intro g
    refine ⟨g.toHasHeightLaw, fun i p b hb f => ?_⟩
    rw [ul_slot, ul_gauge, Q.gauge_diag]
    exact g.cost_eq i p b hb f

end Stage

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

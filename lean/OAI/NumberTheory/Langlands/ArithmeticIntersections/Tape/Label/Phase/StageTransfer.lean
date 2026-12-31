module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.TransferHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAlignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Energization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.UnitMDS

/-!
# Aligning stabilized height

For an epoch construction retaining wire prices at epoch zero,
align the resulting stage's prices (also for arbitrary fresh charts)
with the phase's own height and energy.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase

open Langlands

open Arith Packet

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G} (v : l.Phase m)

variable [HaveTapeSource] [KernelAPI] [RecoveryTheory.{0}] [HaveTapeRank] [Energization]
include v

/-- Matching at one anchor slot at epoch zero suffices: return
through kernel scaling. -/
public lemma align {S : Space} (T : Stage G ℝ S) (ind : T.Indisc)
    (p : Pack) (price : ∀ (f : Profile G),
      l.source.height p.size f = ENNReal.ofReal p.size *
        T.gauge 0 (T.slot p (.single 0 f))) :
    T.Energized l.source.height l.energy := by
  obtain ⟨h, E, e⟩ := Energization.exists_energized T ind
  have law := v.source_good.align_law e.toHasHeightLaw p.size_pos
    (funext fun f => (price f).trans (e.slot_eq ..))
  refine ⟨canonical v law, fun i q b hb f => ?_⟩
  by_cases fit : f.mass < q.size - b.mass
  · rw [e.cost_eq _ _ _ hb, law.affine _ _ fit, e.affine _ _ fit]
  have rk : q.size ≤ (b + Finsupp.single i f).mass := by
    rw [MP.mass_add, MP.mass_single]
    linarith
  rw [v.source_good.height_eq_zero_of_le_mass (le_of_not_gt fit),
    T.mds.full q S.len_one rk, (T.gauge i).top, mul_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase

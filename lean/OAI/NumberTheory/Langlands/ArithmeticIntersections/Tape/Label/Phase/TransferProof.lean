module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochTheoryPlus.Rich
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Energization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.StageTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeWire.Wire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveReversePlaces.ReversePlaces
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RichClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RecoveryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ReverseMotionValid

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase

open Arith Packet

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G} (v : l.Phase m)

attribute [local instance]
  HaveTapeWire.proved HaveTapeRank.proved HaveReversePlaces.proved
  Arith.ReversalAPI.proved Arith.EvalSimplex.proved epochTheoryPlus
  Packet.energization KernelAPI.proved recoveryTheory HaveTapeSource.proved

include v

/-- Return via integer-width wires (actual packets in the reversed
category). Use an epoch stage, then the one-price alignment lemma
at width 1. -/
public theorem aligned_stage :
    ∃ (S : Space) (T : Stage G ℝ S),
      T.Indisc ∧ T.Rich ∧ T.Energized l.source.height l.energy := by
  obtain ⟨A, ⟨r⟩⟩ := exists_reversal R
  have := r.ambient
  obtain ⟨P', m', hr, vm, _⟩ := v.motion.exists_reverse r
  let Q := fun n => l.wire r (levelWidth n)
  obtain ⟨S, T, ind, plus, price⟩ := EpochTheoryPlus.stage vm (hr.horizon v.motion vm v.horizon) Q
    (fun n => (v.wide hr vm (Nat.cast_pos.mpr (levelWidth_pos n))).toGood)
  let p : Pack := ⟨0, default⟩
  refine ⟨S, T, ind, plus, align v T ind p fun f => ?_⟩

  have h : (Q p.level).bundle.height ((Q p.level).slot f) =
      (t.T p.size).height (l.kernel p.size f) := by
    change (r.bundle (t.T p.size)).height (r.cut (l.kernel p.size f)) = _
    rw [Bundle.height, r.d_cut, (v.tape.neutral p.size_pos.le).deg]
    simp [Bundle.height]
  have rank : (Q p.level).bundle.rank = t.mult * p.size :=
    (wire_rank ..).trans (v.tape.rank p.size_pos.le)
  rw [price, rank, ENNReal.ofReal_mul v.tape.mult_pos.le, mul_assoc] at h
  exact (ENNReal.mul_right_inj
      (ENNReal.ofReal_pos.mpr v.tape.mult_pos).ne' ENNReal.ofReal_ne_top).mp
    ((v.source_good.mult_height p.size_pos.le f).trans h.symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase

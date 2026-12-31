module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel

/-! Lie levels via tape witnesses. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {R : Arith} {P : PrimePlaces R} {G : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  {m : PrimeMotion P G}

namespace PrimeMotion

theorem hasWitness_iff :
    m.HasWitness ↔ ∃ (t : Tape P (1/50)) (l : t.Label G), t.Full ∧ l.Phase m := Iff.rfl

theorem IsLevel.exists_witness (h : m.IsLevel) :
    ∃ (t : Tape P (1/50)) (l : t.Label G), t.Full ∧ l.Phase m :=
  hasWitness_iff.mp h.hasWitness

theorem IsLevel.valid (h : m.IsLevel) : m.Valid :=
  let ⟨_, _, _, hp⟩ := h.exists_witness
  hp.motion

end PrimeMotion

theorem Tape.Label.Phase.isLevel {t : Tape P (1/50)} {l : t.Label G}
    (hp : l.Phase m) (hf : t.Full) : m.IsLevel where
  retained_mem := hp.motion.sparse
  continuous_h _ := hp.motion.continuous
  measurable_h := hp.motion.measurable
  horizon := hp.horizon
  hasWitness := PrimeMotion.hasWitness_iff.mpr ⟨_, _, hf, hp⟩

theorem PrimeMotion.isLevel_iff :
    m.IsLevel ↔ ∃ (t : Tape P (1/50)) (l : t.Label G), t.Full ∧ l.Phase m :=
  ⟨IsLevel.exists_witness, fun ⟨_, _, hf, hp⟩ => hp.isLevel hf⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections

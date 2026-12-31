module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-! A single motion has at most one kernel height among all tapes realizing it. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith

class HaveTapeCompare : Prop where
  eq {R : Arith} [Ambient R] {P : PrimePlaces R} {L L' : ℝ}
      {t : Tape P L} {t' : Tape P L'}
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {l : t.Label G} {l' : t'.Label G} {m : PrimeMotion P G}
      (h : l.Phase m) (k : l'.Phase m) : l.source.height = l'.source.height

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L L' : ℝ}
variable {t : Tape P L} {t' : Tape P L'}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {l' : t'.Label G} {m : PrimeMotion P G}

lemma Tape.Label.Phase.unique_height [HaveTapeCompare] (h : l.Phase m) (k : l'.Phase m) :
    l.source.height = l'.source.height :=
  HaveTapeCompare.eq h k

end OAI.NumberTheory.Langlands.ArithmeticIntersections

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.LabelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.MotionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase

/-!
# Preserving phases (statements)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith

class PhaseAPI : Prop extends LabelAPI, MotionAPI where
  pre_map {R S : Arith} [Ambient R] [Ambient S]
    {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}
    {L} {t : Tape P L}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {l : t.Label G} {d : PrimeMotion P G} :
    m.Matches P Q t.uses → l.PrePhase d → (l.map m Q).PrePhase (d.extend m Q)

  pre_amplify {R : Arith} [Ambient R] {P : PrimePlaces R} {A : R.Bundle}
    {L} {t : Tape P L}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {l : t.Label G} {d : PrimeMotion P G} :
    A.Neutral → 0 < A.rank → l.PrePhase d → (l.amplify A).PrePhase d

theorem PhaseAPI.phase_map [PhaseAPI]
    {R S : Arith} [Ambient R] [Ambient S]
    {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}
    {L} {t : Tape P L}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {l : t.Label G} {d : PrimeMotion P G}
    (hm : m.Matches P Q t.uses) (h : l.Phase d) :
    (l.map m Q).Phase (d.extend m Q) :=
  ⟨PhaseAPI.pre_map hm h.toPrePhase,
    (MotionAPI.horizon (hm.mono h.subset) h.motion).mpr h.horizon⟩

theorem PhaseAPI.phase_amplify [PhaseAPI]
    {R : Arith} [Ambient R] {P : PrimePlaces R} {A : R.Bundle}
    {L} {t : Tape P L}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {l : t.Label G} {d : PrimeMotion P G}
    (hne : A.Neutral) (hp : 0 < A.rank) (h : l.Phase d) :
    (l.amplify A).Phase d :=
  ⟨PhaseAPI.pre_amplify hne hp h.toPrePhase, h.horizon⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

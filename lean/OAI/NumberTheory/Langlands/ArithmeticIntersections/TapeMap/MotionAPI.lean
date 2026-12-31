module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Matches.Places
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Motion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Extending motions (statements)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith

class MotionAPI : Prop where
  valid {R S : Arith} [Ambient R] [Ambient S]
    {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}
    {G : Type} [MeasurableSpace G] [TopologicalSpace G] {d : PrimeMotion P G} :
    m.Matches P Q d.retained → d.Valid → (d.extend m Q).Valid

  measure {R S : Arith} [Ambient R] [Ambient S]
    {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}
    {G : Type} [MeasurableSpace G] [TopologicalSpace G] {d : PrimeMotion P G} :
    m.Matches P Q d.retained → d.Valid → (d.extend m Q).measure = d.measure

theorem MotionAPI.horizon [MotionAPI]
    {R S : Arith} [Ambient R] [Ambient S]
    {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {d : PrimeMotion P G}
    (hm : m.Matches P Q d.retained) (hd : d.Valid) :
    (d.extend m Q).Horizon ↔ d.Horizon := by
  unfold PrimeMotion.Horizon
  rw [measure hm hd]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

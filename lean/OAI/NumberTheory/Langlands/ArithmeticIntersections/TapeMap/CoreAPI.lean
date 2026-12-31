module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Matches.Places
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMapSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Transport of core families (statements)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith

theorem uses_subset
    {R S : Arith} {P : PrimePlaces R} {G : Type}
    (s : Sample P G) (m : Map R S) (Q : PrimePlaces S) :
    (s.extend m Q).uses ⊆ s.uses := by
  rintro p ⟨e, he⟩
  exact ⟨m.eval (P.place p) (Q.place p) e, he⟩

class CoreMapAPI : Prop where
  horizon {R S : Arith} [Ambient R] [Ambient S]
    {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {s : Sample P G} {scale} :
    m.Matches P Q s.uses → s.IsHorizon scale → (s.extend m Q).IsHorizon scale

  family {R S : Arith} [Ambient R] [Ambient S]
    {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {s : Sample P G} {A : R.Bundle} {X} :
    m.Matches P Q s.uses → s.IsCoreFamily A X →
      (s.extend m Q).IsCoreFamily (m.bundle A) (fun z => m.g.sub (X z))

theorem CoreMapAPI.core [CoreMapAPI]
    {R S : Arith} [Ambient R] [Ambient S]
    {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {s : Sample P G} {A : R.Bundle} {X}
    (hm : m.Matches P Q s.uses) (h : s.Core A X) :
    (s.extend m Q).Core (m.bundle A) (m.g.sub X) := by
  obtain ⟨_, h, rfl⟩ := h
  exact ⟨_, family hm h, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

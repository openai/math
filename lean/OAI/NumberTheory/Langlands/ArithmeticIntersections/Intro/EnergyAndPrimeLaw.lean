module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro.HeadlinesMain

import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro

open Arith

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    [T2Space G] [SecondCountableTopology G] [Ambient R]
    {l : t.Label G} {m : PrimeMotion P G}

/-- Theorem `intro:energy`: sharp kernel ranks and the spectral height formula. -/
theorem energy (h : l.Phase m) : Energy l m := by
  have := HaveTapeRank.proved
  have := HaveTapeTransfer.proved
  have := modesTheory.{0}
  exact .of_phase h

/-- Theorem `intro:prime`: the prime prescription extends with atomic
part given by the measures of the height formula. -/
theorem primeLaw (h : l.Phase m) : PrimeLaw m.retainedᶜ m.law := by
  have := HaveTapeTransfer.proved
  have := modesTheory.{0}
  exact .of_spectrum h.spectral_energy.spectrum

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Intro

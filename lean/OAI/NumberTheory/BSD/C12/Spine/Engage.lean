module

public import OAI.NumberTheory.BSD.C12.Spine.Payload
public import OAI.NumberTheory.BSD.Central.Deck.PlotStory
public import OAI.NumberTheory.BSD.C11.A.Twin.CanPad
public import OAI.NumberTheory.BSD.Central.Arith.Tests
public import OAI.NumberTheory.BSD.Central.UltraSplit.Core
public import OAI.NumberTheory.BSD.C08.Split.IsUnitary

/-!
# Preparing a system for variation and splitting

One system for all realizations downstream: first prepare a splitting
extension from the player's system; only then form a further
unrestricted limit for use in variation.

Output a payload on this last system, and a plot so variation will
realize in exactly this system (as base of any screens).
The old arrow of the story here still has universal splitting for
this particular compact group.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C12

class Engage [RFClosed] : Prop where
  plot {S : ArithSys} {E : Geo} {G : PhaseGroup} (p : C07.Payload S E G) (h : p.r.IsLawful)
    (ht : S.Tests) [S.A.Dense] [S.A.Trimmed]
    (K : Type) [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]
    [IsIsometricSMul K K] [IsIsometricSMul Kᵐᵒᵖ K]
    [MeasurableSpace K] [BorelSpace K] (hK : C08.Split.IsUnitary K) :
    ∃ (S' : ArithSys) (p' : C07.Payload S' E G) (h' : p'.r.IsLawful)
      (t : (p.deck h).Plot (p'.deck h')),
      S'.Tests ∧ t.story.old.UltraSplit K ∧ C11.CanPad t.story

end OAI.NumberTheory.BSD.C12

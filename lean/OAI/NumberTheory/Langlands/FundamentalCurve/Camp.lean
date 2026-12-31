module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lantern
public import OAI.NumberTheory.Langlands.PointDeck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SectionLaws

/-!
# Horizontal camps

The setting for budget and separation: a regular system, possibly with
restricted starting wires, with tape sections and jet lantern.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

structure Camp (W : WireClass R) (U : R.wires.Sub) (l : t.Label G) (s : Sample P G) : Prop
    extends W.Body U where
  regular : U.Regular
  lamp : Lantern l s (W.deck U)
  sec : (Jet.jetSource l).SectionLaws s

class CampBudget : Prop where
  paid {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    (h : Camp W U l s) {w b} (ok : ((W.deck U).slots l).GOK w 0 b)
    (x : W.space U) (M) [IsTorsion M] :
    (W.deck U).through (W.deck U) l s x 0 b M ≤ (W.deck U).H.deg M

end OAI.NumberTheory.Langlands.FundamentalCurve

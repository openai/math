module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost

/-!
# Narrow profiles
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections
open scoped Topology

class FocusAPI : Prop where
  narrow
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G}
      (h : l.RunSetup m)
      {z : TimeGroup G} {V : Set (TimeGroup G)} (hv : V ∈ 𝓝 z)
      {ε : ℝ} (he : 0 < ε) :
    ∃ g, l.RegularLSC g ∧ l.SlotOK 0 g ∧ 0 < g.mass ∧ g.mass < ε ∧
      Function.support g.toFun ⊆ V ∧ l.slotCost g ≤ ε * g.mass

end OAI.NumberTheory.Langlands.FundamentalCurve

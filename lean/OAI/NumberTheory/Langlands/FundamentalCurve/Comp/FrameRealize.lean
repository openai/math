module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo.Mechanism
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Interface: choose phase preserving all packet projections

For a cover with finite group. This may involve moving to a different
toric tape (an amplification) while keeping both base categories fixed.
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Filter

class FrameRealize : Prop where
  choose {E B : Base} {L} [B.Valid] [Full E.R] [Full B.R] [Ambient B.R]
    (y : Duo E B L)
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] [Finite G]
    {D : B.R.wires.SubRightAct (TimeGroup G)} (d : IsCover B D) :
    ∃ (v : Duo E B L) (l : v.t.Label G) (m : PrimeMotion B.P G),
      v.r = y.r ∧ m.retained ∈ cofinite ∧ l.Phase m ∧ D ≤ m.D ∧ v.Steady l

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp

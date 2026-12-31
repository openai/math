module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Bond
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches
public import OAI.NumberTheory.Langlands.Cover

/-! Interface between turning covers and turning towers. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

public structure Sail : Prop where
  cover {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R} (h : B.Dual E r)
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {D : B.R.wires.SubRightAct (TimeGroup G)} : IsCover B D → ∃ F, IsCover E F ∧ Aligned r D F
  level {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R} (h : B.Dual E r)
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} {n : PrimeMotion E.P G} :
    m.IsLevel → n.IsLevel → m.retained = n.retained →
    (∀ p e f, (h.prime p).Matches e f → m.h p e = n.h p f) → Aligned r m.D n.D

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

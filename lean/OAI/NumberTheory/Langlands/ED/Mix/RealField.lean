module

public import OAI.NumberTheory.Langlands.ED.Mix.Scene
public import OAI.NumberTheory.Langlands.ED.Mix.FieldPoint

/-! # Law for simultaneous point and slot movers -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections FundamentalCurve Arith

variable {R : Arith} [R.NeutralTensor]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}


structure RealField (l : t.Label G) (s : Sample P G) (c : Bool)
    {n : AddMap (s.D.sub.horiz c).R R} (N : n.Mover (s.D.sub.horiz c).F R.nInclT)
    (w : ℝ) (g : Profile G) : Prop extends PointLaw s.D c where
  slot : Priced N (t.mult * g.mass) (t.mult * g.moment) (l.slots.slot w g).deg
  display (F : FieldTest (s.D.sub.horiz c).F R.nInclT) :
    ∃ D : Scene s,
      (∀ z, Displays (F.top (viaMover s.D c z)) (F.low (viaMover s.D c z))
        D.deck (D.low z) (D.high z)) ∧
      Displays (F.top N) (F.low N) (D.raw l w g) (D.rawLow l w g) (D.rawHigh l w g)

end OAI.NumberTheory.Langlands.ED.Mix

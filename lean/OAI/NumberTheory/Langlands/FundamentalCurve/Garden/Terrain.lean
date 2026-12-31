module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates
public import OAI.NumberTheory.Langlands.Provision
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Manuscript

/-! # Standing setting, and one-phase guarantees used in the output -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)

/-- Slot depths on realization at every prime in use, for every enclosing box,
just as for the wall itself. -/
def Depth : Prop :=
  ∀ {p u w f} (B : Box L), p ∈ t.uses → u ≤ w → l.SlotOK 0 f → f ≤ B.profile →
    (P.place p).VanishesTo (l.slots.rad p u w f) (B.lowerDepth p (w - u)) ∧
    (P.place p).CapturesLoss (l.slots.rad p u w f) (B.upperDepth p (w - u))

/-- Convenience facts on a unit phase. -/
structure Staples : Prop extends l.UnitPhase m where
  ms : t.ManuscriptTape
  prices : l.Prices m
  depth : Depth l

variable [R.NeutralTensor]
variable [Division]

/-- Facts on a unit phase with scalars. -/
structure Terrain : Prop extends Staples l m where
  valid : s.Valid
  effective : s.target.Effective
  height : s.IsHeight s.space
  floor : DanceDeck m false
  scalar : (m.scalar s false).Valid
  target : (m.scalar s false).target.Effective

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden

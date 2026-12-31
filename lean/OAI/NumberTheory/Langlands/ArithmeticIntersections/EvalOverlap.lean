module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Evaluated overlap
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : Place R} (e : v.Eval) (s : Specialization v)

/-- The length of overlap of packets: the codimension of the sum of the two cuts
on the window. -/
def overlap (t : ℝ) (A : R.Bundle) (X Y : A.Cut) : ℝ :=
  e.len (v.reduce (-t) 0 A.obj) - e.len (s.sp (-t) 0 A X ⊔ s.sp (-t) 0 A Y).obj

theorem overlap_comm (t : ℝ) (A : R.Bundle) (X Y : A.Cut) :
    e.overlap s t A X Y = e.overlap s t A Y X := by unfold overlap; rw [sup_comm]

variable {P : PrimePlaces R} {L : ℝ} {T : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- The overlap on a labelled tape. -/
def tapeOverlap (l : T.Label G) (w t : ℝ) (A B : Profile G) : ℝ :=
  e.overlap s t (T.T w) (l.kernel w A) (l.kernel w B)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (l : T.Label G)

/-- The generic rank properties needed here. -/
structure Tape.Label.RankedPackets : Prop where
  pos : 0 < T.mult
  codim (w) (hw : 0 ≤ w) (A : Profile G) :
    (T.T w).rank - rk (l.kernel w A) = T.mult * min w A.mass
  sup_top {A B : Profile G} (hd : Disjoint (Function.support A) (Function.support B))
    {w} (hw : A.mass + B.mass ≤ w) : l.kernel w A ⊔ l.kernel w B = ⊤
  anti (w) (hw : 0 ≤ w) : Antitone (l.kernel w)
  continuous (w) (hw : 0 ≤ w) : Continuous (l.kernel w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections

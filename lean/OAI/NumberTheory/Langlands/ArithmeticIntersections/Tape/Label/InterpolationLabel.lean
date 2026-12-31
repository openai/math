module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile

/-!
# Labels on tapes, profiles and kernels

Paper 1, `transfer:label`, `transfer:profile`. These definitions do not assume
the tape axioms. See also `LocalAt` (local specialization compatibility).

We represent projectors by their summands (cuts). This is equivalent, since
a decomposition into complementary cuts gives a projector on the first along
the second. For Borel labels we require the Boolean algebra rule (preservation
of intersection + Haar rank fractions; preservation of union then follows by
rank). Hence any finite list of labels has the common splitting into cells
of its Boolean algebra. Projector products represent intersections, and
therefore commute. For restrictions and radices we use the equivalent test on
summands instead of the projector equation.

We give the slot kernel by a criterion, to avoid choices of simple approximants:
the largest cut for which the rank of its projection onto any rectangle is at most
the `L¹` mass in the rectangle not covered by the profile (times multiplier).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Tape

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- A labeling by a group `G` (data field, even without its group structure).
The cut `cell B w s` represents labels **in** `s`, i.e., discarded by a vanishing test there.
The values at non-measurable sets are unused. -/
structure Label (t : Tape P L) (G : Type) where
  cell (B : Box L) (w : ℝ) (s : Set G) : (t.S B w).Cut

namespace Label

open MeasureTheory.Langlands

variable {G : Type} {t : Tape P L} (l : t.Label G)

/-- Slot cut expressing vanishing on subbox `C` on labels in `s`. -/
def test (B C : Box L) (w : ℝ) (s : Set G) : (t.S B w).Cut :=
  (t.resG B C w).pull (l.cell C w sᶜ)

variable [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Rules for labels on the generic fiber. -/
structure Valid : Prop where
  inter (B w) {s s'} : MeasurableSet s → MeasurableSet s' →
    l.cell B w (s ∩ s') = l.cell B w s ⊓ l.cell B w s'
  rank (B w) {s} : MeasurableSet s →
    R.rank (l.cell B w s).obj = (t.S B w).rank * (haarProb G).real s
  res {B C} (w) {s} : C ≤ B → MeasurableSet s →
    (t.resG B C w).push (l.cell B w s) ≤ l.cell C w s
  rad {p} (B) {u w} {s} : p ∈ t.uses → u ≤ w → MeasurableSet s →
    (t.radSG p B u w).push (l.cell B u s) ≤ l.cell B w s

/-- Candidate lower bound for the slot kernel (all rectangle inequalities). -/
def candidate (B : Box L) (w : ℝ) (f : Profile G) (X : (t.S B w).Cut) : Prop :=
  ∀ C, C ≤ B → ∀ (s : Set G) (hs : MeasurableSet s),
    R.rank X.obj - R.rank (X ⊓ l.test B C w s).obj ≤ t.mult * (C.bar hs - f).mass

open Classical in
/-- Greatest element satisfying a predicate (default top). -/
def greatest {α : Type*} [Preorder α] [Top α] (p : α → Prop) : α :=
  if h : ∃ x, IsGreatest {y | p y} x then h.choose else ⊤

/-- Slot kernel, using the profile clipped to the box. -/
def slotK (B : Box L) (w : ℝ) (f : Profile G) : (t.S B w).Cut :=
  greatest (l.candidate B w f)

open Classical in
/-- Summand for labels with log frequencies: joint mask on a slot.
Valid for measurable `s`. -/
def mask (B : Box L) (w : ℝ) (s : Set (TimeGroup G)) : (t.S B w).Cut :=
  if h : MeasurableSet s then l.slotK B w (B.profile.restrict h.compl) else ⊥

/-- The interpolation kernel `K_w(f)`, used at nonnegative widths. -/
def kernel (w : ℝ) (f : Profile G) : (t.T w).Cut :=
  greatest (fun X ↦ ∀ B, X ≤ (t.evG B w).pull (l.slotK B w f))

/-- Regularity of a profile. -/
def Regular (f : Profile G) : Prop :=
  ∀ B w, (t.S B w).Rational (l.slotK B w f)

/-- Quotient degree (in multiplier units), for regular profiles. -/
def qdeg (B : Box L) (w : ℝ) (f : Profile G) : ℝ :=
  let A := t.S B w
  (A.deg - (A.d (l.slotK B w f)).toReal) / t.mult

end Label
end Tape
end OAI.NumberTheory.Langlands.ArithmeticIntersections

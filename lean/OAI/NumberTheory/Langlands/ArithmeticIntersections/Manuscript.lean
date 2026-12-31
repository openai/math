module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Red
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Full list of tape axioms

`Tape.Exact` includes the laws left out of our working definition
`Tape.Valid` (see `Tape.Laws`); `Tape.ManuscriptTape` puts in fullness as well.
Bandwidth, widths, ages, ranks and degrees are as in Paper 1
`transfer:tape`, **before** dividing by the multiplier. A finite
biproduct formulation of the period isomorphism uses the slot
evaluations themselves as projections from the reduced source
(no arbitrary choice of product).

The equivalence states that within the ordinary context of rank
completeness as used in the manuscript, our definition has the
apparently omitted axioms. Without rank completeness one can just
ask for exactness explicitly.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac
open Arith

/-- Simultaneous map to the direct sum is an isomorphism.
Equivalently: the given family is a set of product projections. -/
def ExhibitsSum {C : Ac} [Abel C] {X : C} {ι : Type} {Y : ι → C}
    (s : Finset ι) (f : ∀ i, Mor X (Y i)) : Prop :=
  ∃ g : ∀ i, Mor (Y i) X,
    (∀ i ∈ s, g i ≫ₐ f i = aid _) ∧
    (∀ i ∈ s, ∀ j ∈ s, j ≠ i → g i ≫ₐ f j = 0) ∧
    ∑ i ∈ s, f i ≫ₐ g i = aid _

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

structure Tape.Exact (t : Tape P L) : Prop extends valid : t.Valid where
  maximal {w} (nw : 0 ≤ w) (s : Finset (Box L))
      (disj : (s : Set (Box L)).Pairwise (fun B C => Disjoint B.band.region C.band.region)) :
    R.rank (s.inf fun B => (t.evG B w).ker).obj =
      t.mult * max (w - ∑ B ∈ s, B.mass) 0
  capture {p} (hp : p ∈ t.uses) (B : Box L) {u w : ℝ} (le : u ≤ w)
      {a b : ℝ} (len : B.upperDepth p (w-u) ≤ b-a) :
    (P.place p).len (t.radSR p p B u w a b).ker.obj = (t.S B w).deg - (t.S B u).deg
  finite_ev (B) (w : ℝ) :
    (((t.T w).d (t.evG B w).ker).toReal : EReal) = (t.T w).d (t.evG B w).ker
  period_iso {p} (hp : p ∈ t.uses) {s x y h} (hh : 0 < h)
      (par : FBand.Partition s x y) (len : y - x = logPrime p)
      {a b : ℝ} (le : a ≤ b) :
    ExhibitsSum s (fun I => t.evR p ⟨I,h,hh⟩ (h * logPrime p) a b)
  slide_cross {p j B C a b c d} (hp : p ∈ t.uses)
      (h : Cross p j B C a b) (k : Cross p j B C c d)
      (ac : a ≤ c) (bd : b ≤ d) (w) :
    t.cross p B C w a b ≫ₐ (P.place p).slide a b c d _ =
      (P.place p).slide a b c d _ ≫ₐ t.cross p B C w c d
  translate_cross {p j B C a b c d z} (hp : p ∈ t.uses)
      (h : Cross p j B C a b) (k : Cross p j B C c d)
      (same : width a b = width c d) (dz : b + z = d) (w) :
    t.cross p B C w c d ≫ₐ ((P.place p).translateIso same dz _).inv =
      ((P.place p).translateIso same dz _).inv ≫ₐ
        ((P.place p).shift z).map (t.cross p B C w a b)

def Tape.ManuscriptTape (t : Tape P L) : Prop :=
  t.Exact ∧ t.Full

class HaveTapeExact : Prop where
  iff {R : Arith} [LengthComplete R.G] {P : PrimePlaces R} {L : ℝ} (t : Tape P L) :
    t.Exact ↔ t.Valid

lemma Tape.Valid.exact [HaveTapeExact] [LengthComplete R.G] {t : Tape P L} :
    t.Valid → t.Exact :=
  (HaveTapeExact.iff t).mpr

end OAI.NumberTheory.Langlands.ArithmeticIntersections

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Kit
public import OAI.Probability.Langlands.ProbabilityDefs
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Old vertical singular numbers

Abstract singular API, one calendar stage, one sample.

* Log sizes here before division by the clock stage number.
* See "Singular numbers and rectangular tests" for the basic properties.
* The final two rules will do row/column amplification via binary doubling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open MeasureTheory
open scoped Ac NNReal

/-- Mass strictly above a threshold. -/
def tail (μ : Measure ℝ) (t : ℝ) : ℝ := μ.real (Set.Ioi t)

/-- Singularity calculus for vertical baths. -/
structure Scroll (C : Ac.{0}) [Tensor C] where
  law : (A B : Dress C) → Mor A.obj B.obj → Measure ℝ

variable {C : Ac.{0}} [Tensor C]

namespace Scroll

open Probability.Langlands

variable (s : Scroll C)

/-- Zero cost. -/
def clean (A B : Dress C) (f : Mor A.obj B.obj) : Prop :=
  callPayoff (s.law A B f) 0 = 0

/-- Zero-cost iso, both ways. -/
def isometry (A B : Dress C) (f : IsoA A.obj B.obj) : Prop :=
  s.clean A B f.hom ∧ s.clean B A f.inv

structure Law (k : Kit C) : Prop where
  finite {A B : Dress C} (ha : A.Valid k) (hb : B.Valid k) (f) :
    IsFiniteMeasure (s.law A B f)
  mass {A B : Dress C} (ha : A.Valid k) (hb : B.Valid k)
      {M : C} (f : Mor A.obj M) (g) :
    (s.law A B (f ≫ₐ g)).real Set.univ ≤ k.rank M
  ceiling {A B : Dress C} {a b} (ha : A.Band k a) (hb : B.Band k b)
      {c f} (h : k.Pays c f) :
    s.law A B f (Set.Ioi (a + b + k.cost c)) = 0

  add {A B : Dress C} (ha : A.Valid k) (hb : B.Valid k) (f g t) :
    callPayoff (s.law A B (f + g)) t ≤
      callPayoff (s.law A B f) t + callPayoff (s.law A B g) t
  seq {A B D : Dress C} (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k) (f g u v) :
    callPayoff (s.law A D (f ≫ₐ g)) (u+v) ≤
      callPayoff (s.law A B f) u + callPayoff (s.law B D g) v
  id {A : Dress C} (ha : A.Valid k) :
    s.law A A (aid _) = ENNReal.ofReal (k.rank A.obj) • Measure.dirac 0
  tensor {A B D E : Dress C} (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k) (he : E.Valid k)
      (f g) :
    s.law (A.pair B) (D.pair E) (f ⊗ₐ g) = s.law A D f ∗ s.law B E g

  free {X Y : C} (hX : k.good X) (hY : k.good Y)
      {f : Mor X Y} (hf : k.Free f) (c) :
    s.clean (.leaf X c) (.leaf Y c) f

  fuse_one (c) : s.isometry .one (.leaf (tUnit C) c) (.refl _)
  fuse_pair {X Y} (hX : k.good X) (hY : k.good Y) (c) :
    s.isometry (.pair (.leaf X c) (.leaf Y c)) (.leaf (X ⊗ₒ Y) c) (.refl _)
  assoc {A B D : Dress C} (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k) :
    s.isometry ((A.pair B).pair D) (A.pair (B.pair D)) (tAssoc _ _ _)
  braid {A B : Dress C} (ha : A.Valid k) (hb : B.Valid k) :
    s.isometry (A.pair B) (B.pair A) (tBraid _ _)
  lunit {A : Dress C} (ha : A.Valid k) : s.isometry (.pair .one A) A (tLUnit _)
  runit {A : Dress C} (ha : A.Valid k) : s.isometry (A.pair .one) A (tRUnit _)

  /-- Lower bound on tail mass when both cylinders fit into an arrow. -/
  row {A B D : Dress C} (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k)
      (f g) {l r}
      (hl : s.clean (A.pair B) D l) (hr : s.clean (B.pair A) D r)
      (hl' : k.Free l) (hr' : k.Free r)
      (el : l ≫ₐ g = f ▷ₐ B.obj) (er : r ≫ₐ g = B.obj ◁ₐ f) (t) :
    k.rank B.obj ^ 2 - tail (s.law D (B.pair B) g) t ≤
      (k.rank B.obj - tail (s.law A B f) t) ^ 2
  col {A B D : Dress C} (ha : A.Valid k) (hb : B.Valid k) (hd : D.Valid k)
      (f g) {l r}
      (hl : s.clean D (B.pair A) l) (hr : s.clean D (A.pair B) r)
      (hl' : k.Free l) (hr' : k.Free r)
      (el : g ≫ₐ l = f ▷ₐ A.obj) (er : g ≫ₐ r = A.obj ◁ₐ f) (t) :
    k.rank A.obj ^ 2 - tail (s.law (A.pair A) D g) t ≤
      (k.rank A.obj - tail (s.law A B f) t) ^ 2

end Scroll

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

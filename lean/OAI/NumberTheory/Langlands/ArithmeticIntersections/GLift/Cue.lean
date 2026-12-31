module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap

/-!
# Cue inequality: disagreement at staggered thresholds

Normalized local displacement bounds non-inclusion at sufficiently
short widths (in proportion to the stagger).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open Arith EN
variable {K : LabelKit} {R : Arith} [HaveSys] [LengthComplete R.G]
    {N : Sky K R}

def Cues (G : GLift N) : Prop :=
  ∀ (v : R.Place) (e : v.Eval) (t : PosReal) {A} (x y : State N.gen A)
    (s r T a b : ℝ), 0 < r → 0 < T → b - a = r * T →
    let h := v.canSpec.sp a b (G.row t A).bdl
    e.gap (h ((G.flag t x).ge (s+r))) (h ((G.flag t y).ge s)) ≤
      √t.val * dist (N.fiberSun e (dilate T x)) (N.fiberSun e (dilate T y))

def CuesAt (G : GLift N) : Prop :=
  ∀ (v : R.Place) (t : PosReal) {A} (x y : State N.gen A)
    (s r T a b : ℝ), 0 < r → 0 < T → b - a = r * T →
    let h := v.canSpec.sp a b (G.row t A).bdl
    gap (h ((G.flag t x).ge (s+r))) (h ((G.flag t y).ge s)) / v.weight ≤
      √t.val * dist (N.sun v (dilate T x)) (N.sun v (dilate T y))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

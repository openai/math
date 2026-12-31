module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ZoomDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassRequest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Hull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Base.Regular

/-!
# Zoom flow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

def Stream.amp {p} {R : Arith} {v : R.Place} {X : R.Bundle}
    (s : Stream p v X) (Z : R.Bundle) : Stream p v (Z.tensor X) where
  win y t := ampWin v 0 t Z X (s.win y t)

def Flow.zoom {B : Base} {s : Spindle B.R} (d : Flow B s)
    (c : ℝ) (Z : B.R.Bundle) : Flow B (s.zoom c Z) where
  stream w p _ ι r :=
    (d.stream (zoomFactor c * w) p ι ((Glass.zoom c).request r)).amp Z

class Flow.ZoomAPI : Prop where
  good [LMS.RevalueAPI.{0}]
    {B : Base} [Full B.R] [B.Regular]
    {s : Spindle B.R} {d : Flow B s} {T} (c : ℝ) {Z : B.R.Bundle} :
    s.Valid B.pal Set.univ 1 → d.Good T → Z.Neutral → Z.rank = Real.exp c →
    (d.zoom c Z).Good T ∧ (d.zoom c Z).marking T ≤ Marking.hull (d.marking T)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

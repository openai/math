module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScaleDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassRequest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift

/-!
# Scaling of flows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

def Stream.scale {p} {R : Arith} {v : R.Place} {X : R.Bundle}
    (s : Stream p v X) (c : {x : ℝ // 0 < x}) : Stream p (v.scale c) (X.scale c) where
  win y t :=
    ((v.scales_scale c).reduceIso (mul_zero _) (mul_div_cancel₀ t c.2.ne') _).hom.push
      (s.win y (t / c))

def Flow.scale {B : Base} {s : Spindle B.R} (d : Flow B s)
    (c : {x : ℝ // 0 < x}) : Flow (B.scale c) (s.scale c) where
  stream w p _ ι r := (d.stream w p ι ((Glass.scale c).request r)).scale c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

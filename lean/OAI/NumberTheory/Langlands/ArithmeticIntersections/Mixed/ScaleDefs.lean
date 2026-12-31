module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scale

/-!
# Scaling of spindles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith}

@[instance_reducible] def Hub.scale (x : Hub R) (c : {x : ℝ // 0 < x}) : Hub (R.scale c) where
  X := x.X.scale c
  L := x.L
  slot F f := x.slot F ((Glass.scale c).read f)

@[instance_reducible] def Spindle.scale (s : Spindle R) (c : {x : ℝ // 0 < x}) :
    Spindle (R.scale c) where
  node w := ((s.hub w).scale c).toNode
  slot w := ((s.hub w).scale c).slot
  rad w v i := s.rad w v i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowScale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Scale
public import OAI.NumberTheory.Langlands.Base.Regular

/-!
# Compatibility of descendants under degree scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

class Flow.ScaleAPI : Prop where
  good [LMS.RevalueAPI.{0}]
    {B : Base} [Full B.R] [B.Regular]
    {s : Spindle B.R} {d : Flow B s} {T}
    (c : {x : ℝ // 0 < x}) [Full (B.scale c).R] [(B.scale c).Regular] :
    s.Valid B.pal Set.univ 1 → d.Good T →
    (d.scale c).Good T ∧ Marking.Resizes B c (d.marking T) ((d.scale c).marking T)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

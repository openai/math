module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Ray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Cargo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ColorLane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.ColorReverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Loading primal cargo
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

variable {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
  {F : GField} {c : t.Color F} (hc : c.Valid)
  {R' : Arith} (r : Reversal R R') (Q : PrimePlaces R')

@[implicit_reducible] def fullRay (t : ETape P L) (B : Box L) : Ray t.T :=
  ⟨_, t.ev B, fun p => t.radS p B⟩

@[implicit_reducible] def ray (B : Box L) (s : Set F.G) : Ray t.T :=
  ⟨fun w => (hc.rational B w s).subbundle, (c.lane B s).ev, (c.lane B s).rad⟩

/-- The primal slot quotients dual to the emitter saturated color subbundles. -/
@[implicit_reducible] def load : Cargo (t.rev r Q) F where
  port B s := (ray hc B s).port r
  deliver B s w := r.map _ _ (c.sat B w s).incl

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

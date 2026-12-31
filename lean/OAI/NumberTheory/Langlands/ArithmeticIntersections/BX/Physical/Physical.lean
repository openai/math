module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MultiStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil

/-! # Physical payload of simultaneous realization

This is the *selected* form, with a full Gaussian lift,
not to be confused with
* a stage prepared for physical selection;
* the more portable physical payload of `Persistence.System`,
  with the installations and regular states but no selected
  entropic generic cone.

Marking the digit payload (separately from literal
or other companion data) at every rate and lift scale;
joint Jensen is a separate assertion. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

structure Physical (B : Base) [HaveSys] [LengthComplete B.R.G]
    (T : PlaceTower) where
  kit : LabelKit
  atlas : RateAtlas kit
  sky : Sky kit B.R
  lift : GLift sky
  screen : Sky.Screen B sky ((Meters.Physical.script T).multi atlas)

namespace Physical
variable {B : Base} {T : PlaceTower}

def marking [HaveSys] [LengthComplete B.R.G] (P : Physical B T) : Marking B :=
  P.screen.mark P.lift (Meters.Physical.stencil.multi P.atlas)

structure Valid [HaveSun] [Full B.R] (P : Physical B T) : Prop where
  lift : P.lift.Good
  screen : P.screen.Valid Set.univ P.sky.gen.rate 1
  rate (w L) : P.sky.gen.rate (P.atlas w L) = w * Meters.Physical.rate L

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

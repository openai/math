module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Physical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GoodPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.MarkSlot

/-! # Physical systems viewed at a single rate -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical
open Arith

variable {B : Base} {T : PlaceTower}

section
variable [HaveSys] [LengthComplete B.R.G] (P : Physical B T) (w : PosReal)

abbrev skyAt : Sky finiteKit B.R := P.sky.pull (P.atlas w)
abbrev liftAt : GLift (P.skyAt w) := P.lift.pull (P.atlas w)
abbrev screenAt : Sky.Screen B (P.skyAt w) (Meters.Physical.script T) := P.screen.slot w

theorem markAt_le :
    (P.screenAt w).mark (P.liftAt w) Meters.Physical.stencil ≤ P.marking :=
  iSup_mono fun t => P.screen.mark_slot_le P.lift _ w t

end

namespace Valid

variable [HaveSun] [Full B.R] {P : Physical B T} (h : P.Valid)
include h

theorem liftAt (w) : (P.liftAt w).Good := by
  have := h.lift
  unfold Physical.liftAt
  infer_instance

theorem screenAt (w) :
    (P.screenAt w).Valid Set.univ Meters.Physical.rate w :=
  h.screen.slot w (h.rate w)

end Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical

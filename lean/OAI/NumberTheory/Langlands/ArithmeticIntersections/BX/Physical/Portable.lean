module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Physical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PersistenceSky
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.FromSky
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GoodPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.PasteSector
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.MarkSlot

/-! # From selected to portable physical payload -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical
open Arith Persistence

variable {B : Base} {T : PlaceTower}

section
variable [HaveSys] [LengthComplete B.R.G] (P : Physical B T)

def system : Portable B T :=
  P.screen.system P.lift

theorem portable_marking_le : P.system.marking ≤ P.marking :=
  iSup_le fun w =>
    (P.screen.mark_slot_le P.lift Meters.Physical.stencil w 1).trans
      (le_iSup (fun t => (P.screen.run P.lift t).mark _) 1)

end

theorem Valid.portable [HaveSun] [Full B.R] [B.Regular] [Grouping B.R] [GroupingEval B.R]
    {P : Physical B T} (h : P.Valid) : P.system.Correct := by
  have := h.lift
  refine h.screen.system_of_paste P.lift h.rate ?_
  intro w p
  have := (P.lift.pull (P.atlas w)).blue
  exact (P.sky.pull (P.atlas w)).paste p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical

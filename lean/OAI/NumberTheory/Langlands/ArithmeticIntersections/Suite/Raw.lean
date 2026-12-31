module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.Base.PalettesBase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint

/-!
# The persistent raw system

Paper 1 simultaneous conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

open Arith Mixed Reel
set_option autoImplicit false

open Persistence

variable [HaveSun]

/-- The generators we explicitly transport under arithmetic changes:
physical, literal and spindle-with-motion. Also use zooms of the latter;
also read the spindle in reversal. -/
structure Raw (B : Base) [Full B.R] (T : PlaceTower) where
  spindle : Spindle B.R
  flow : Flow B spindle
  physical : Portable B T
  archive : Archive B

namespace Raw

variable {B : Base} [Full B.R] {T : PlaceTower} (x : Raw B T)

def marking : Marking B := x.archive.marking ⊔ (x.flow.marking T ⊔ x.physical.marking)

structure Valid : Prop where
  spindle : x.spindle.Valid B.pal Set.univ 1
  flow : x.flow.Good T
  physical : x.physical.Correct
  archive : x.archive.Valid
  joint : x.marking.Joint

theorem flow_le : x.flow.marking T ≤ x.marking := le_sup_left.trans le_sup_right
theorem physical_le : x.physical.marking ≤ x.marking := le_sup_right.trans le_sup_right
theorem archive_le : x.archive.marking ≤ x.marking := le_sup_left

end Raw
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

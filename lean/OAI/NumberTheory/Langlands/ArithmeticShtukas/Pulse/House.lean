module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Meter

/-!
# Arena in a sky
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

open ArithmeticIntersections Meters

structure House (B : Base) (N : Sky finiteKit B.R) (E : GField) where
  P : PlaceTower
  w : ℝ
  meter : Meter B N
  loc (j : Post E) : PhysicalModel j.1 (N.loc (spot B j.2))

variable {B : Base} {N : Sky finiteKit B.R} {E : GField}

abbrev House.D (H : House B N E) : Arena E where
  P := H.P
  w := H.w
  W := N.world (fun j => spot B j.2)
  meter := H.loc

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

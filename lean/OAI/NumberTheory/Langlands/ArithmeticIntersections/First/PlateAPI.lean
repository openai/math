module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.LaunchAPI.LaunchAPI

/-!
# Using the plate as the machine in both the early and the full stages
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Arith

class PairAPI : Prop where
  offer [Fire] [HaveSun] {o : OrdFrame} {T : PlaceTower} {B : Base}
      {C : GField → ℝ} {N : Sky o.kit B.R} [B.Valid] (G : GLift N)
      [G.Good] [N.Good] [N.Mirror] (P : Plate N T C) :
    P.machine.Offer B

class PostAPI : Prop where
  launch [Fire] [HaveSun] {o : OrdFrame} {T : PlaceTower} {B : Base}
      {C : GField → ℝ} {N : Sky o.kit B.R} [B.Valid] (G : GLift N)
      [G.Good] [N.Good] [N.Mirror] (P : Plate N T C) (full : P.machine.Full) :
    P.machine.Launch G.press P.screen

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Dock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift

/-! # Reading local operations off the Gaussian lift -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open Arith

variable {o : OrdFrame} {B : Base} [HaveSys] [LengthComplete B.R.G]
  {N : Sky o.kit B.R}

def press (G : GLift N) : First.Press N where
  row := G.row
  loc t v _ x := G.loc t v x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

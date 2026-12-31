module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Display
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Script
public import OAI.NumberTheory.Langlands.StrongStencil

/-! # Ordinary payload -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

abbrev Ordinary (B : Base) [HaveSys] [LengthComplete B.R.G]
    (T : PlaceTower) (C : GField → ℝ) (o : OrdFrame) :=
  Display B (First.narrow o T C)

variable {B : Base} {T : PlaceTower} {C : GField → ℝ} {o : OrdFrame}

def Ordinary.marking [HaveSys] [LengthComplete B.R.G] (D : Ordinary B T C o) : Marking B :=
  D.mark (Meters.Ordinary.strong o)

abbrev Ordinary.Correct [HaveSun] [Full B.R] (D : Ordinary B T C o) : Prop :=
  D.Valid Set.univ o.labScale.rate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.System.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil

/-! # Portable physical payload -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Arith Meters

variable {B : Base}

def System.mark [HaveSys] [LengthComplete B.R.G] {T : Script finiteKit}
    (D : System B T) (d : Stencil T.samples) : Marking B :=
  ⨆ w, (D.run w).mark d

/-- Physical payload for transport. -/
abbrev Portable (B : Base) [HaveSys] [LengthComplete B.R.G] (T : PlaceTower) :=
  System B (Physical.script T)

def Portable.marking [HaveSys] [LengthComplete B.R.G] {T}
    (D : Portable B T) : Marking B :=
  D.mark Physical.stencil

abbrev Portable.Correct [HaveSun] [Full B.R] {T} (D : Portable B T) : Prop :=
  D.Valid Physical.rate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence

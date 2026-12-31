module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark

/-! # A stage carrying a script -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
open Arith Meters

variable {K : LabelKit}

structure Swatch (B : Base) [HaveSys] [LengthComplete B.R.G]
    (o : Loom K) (T : Script K) where
  stage : Stage B o
  tape : Tape stage T

namespace Swatch
variable {B : Base} {o : Loom K} {T : Script K}

section
variable [HaveSys] [LengthComplete B.R.G] (P : Swatch B o T)

abbrev mark (d : Stencil T.samples) : Marking B := P.tape.mark d

abbrev Tight (E : Set Nat.Primes) : Prop := P.tape.Tight E

end

abbrev Level [HaveSys] [Coherent B.R] (P : Swatch B o T) : Prop := P.tape.Level

variable [HaveSun] [Full B.R] (P : Swatch B o T)

/-- Does not require `Level`, although in applications over base
arithmetics in good standing, it too can be recovered by
selection (when E nonempty). -/
structure Valid (E : Set Nat.Primes) : Prop where
  stage : P.stage.Valid
  tape : P.tape.Valid E

end Swatch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

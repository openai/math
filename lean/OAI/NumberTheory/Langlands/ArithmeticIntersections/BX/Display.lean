module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Mirror

/-! # Display: a selection reading a script -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Meters Arith

variable {K : LabelKit}

structure Display (B : Base) [HaveSys] [LengthComplete B.R.G] (T : Script K) where
  sky : Sky K B.R
  lift : GLift sky
  screen : Sky.Screen B sky T

namespace Display
variable {B : Base} {T : Script K}

def mark [HaveSys] [LengthComplete B.R.G] (D : Display B T)
    (d : Stencil T.samples) : Marking B :=
  D.screen.mark D.lift d

variable [HaveSun] [Full B.R]

structure Valid (D : Display B T) (E : Set Nat.Primes) (r : Lab K → ℝ) : Prop where
  lift : D.lift.Good
  screen : D.screen.Valid E r 1
  mirror : D.sky.Mirror

theorem Valid.rate {D : Display B T} {E r} (h : D.Valid E r) :
    D.sky.gen.rate = r :=
  funext fun _ => (h.screen.rate_eq _).trans (one_mul _)

end Display
end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Sky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.EN.Print.PrintSquare

/-!
# Arithmetic Gaussian lifts, P1 realization:RP:lift

Time `t : PosReal` indexes scale-the-metric by `√t`, i.e.
`λ = √t`. Each register system consists of a symmetric
monoidal assignment of neutral dimension-one rows, acting
on gates by integral isomorphisms. For this time the lift
prints the sky points in the arithmetic. Finally there
is a symmetric monoidal identification of two copies of
the half-time assignment with the full-time one (so as to
identify each printed point with a square).

This file is the data. See `GLift.Good` for requirements.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open EN Selection Arith

variable {K : LabelKit} {R : Arith} [HaveSys] [LengthComplete R.G]

structure GLift (N : Sky K R) where
  regs (t : PosReal) : Regs K.groupoid R
  gen (t) : Print N.gen R.generic (regs t).toSGFun t
  loc (t) (v : R.Place) : Print (N.loc v) v.system (regs t).toSGFun t
  fiber (t) {v : R.Place} (ω : v.Eval) : Print (N.fiber ω) ω.system (regs t).toSGFun t
  square (t : Time) : SGBin (regs t.half).toSGFun (regs t.half).toSGFun (regs t).toSGFun

namespace GLift

variable {N : Sky K R} (G : GLift N)

/-- Register. -/
abbrev row (t : PosReal) (A : Lab K) : Row R.B := (G.regs t).row A

theorem neutral (t : PosReal) (A) : (G.row t A).bdl.Neutral := (G.regs t).neutral A

theorem dim (t : PosReal) (A) : (G.row t A).dim = 1 := (G.regs t).dim A

/-- Reading the lift as generic flags on cuts. -/
def flag (t : PosReal) {A} (x : State N.gen A) : Score2 (G.row t A).bdl.Cut :=
  (G.row t A).toScore (G.gen t x)

/-- Identify the full-time row with two half-time copies. -/
abbrev squareIso (t : Time) (A) :
    (G.row t.half A * G.row t.half A).Iso (G.row t A) :=
  (G.square t).iso A

end GLift
end OAI.NumberTheory.Langlands.ArithmeticIntersections

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Join
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift
public import OAI.NumberTheory.Langlands.Screen

/-! # A prospective selection -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open Arith EN

variable {B : Base} {K : LabelKit} {o : Loom K}
  [HaveSys] [LengthComplete B.R.G]

/-- A Gaussian lift on the specified registers. -/
structure Draft (S : Stage B o) where
  sky : Sky K B.R
  gen (t) : Print sky.gen B.R.generic (S.regs t).toSGFun t
  loc (t) (v : B.R.Place) : Print (sky.loc v) v.system (S.regs t).toSGFun t
  fiber (t) {v : B.R.Place} (ω : v.Eval) :
    Print (sky.fiber ω) ω.system (S.regs t).toSGFun t

namespace Draft

variable {S : Stage B o} (D : Draft S)

@[instance_reducible]
def lift : GLift D.sky where
  regs := S.regs
  gen := D.gen
  loc := D.loc
  fiber := D.fiber
  square := S.square

/-- Recording a screen. -/
def record {T : Meters.Script K} (M : Sky.Screen B D.sky T) : Tape S T where
  sample t _ i := D.loc t _ (M.sample i)
  shot t i := D.gen t (M.shot i)

end Draft
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

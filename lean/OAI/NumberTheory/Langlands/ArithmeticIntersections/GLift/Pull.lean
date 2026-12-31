module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGoodPull
public import OAI.NumberTheory.Langlands.EN.Print.PrintPull

/-! # Gaussian data along repetitions -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open EN Arith

variable {K L : LabelKit} {R : Arith} [HaveSys] {N : Sky L R}

/-- Pull the Gaussian data. -/
@[instance_reducible]
def pull [LengthComplete R.G] (G : GLift N) (F : KitFun K L) : GLift (N.pull F) where
  regs t := (G.regs t).pull F.sg
  gen t := (G.gen t).pull F
  loc t v := (G.loc t v).pull F
  fiber t _ ω := (G.fiber t ω).pull F
  square t := (G.square t).pre F.sg

variable [Coherent R] (G : GLift N) [G.Sound]

instance (F : KitFun K L) : (G.pull F).Sound where
  blue := letI := G.blue; inferInstance
  height t _ x := G.height t (repeated x)
  reg_iff t _ _ x := G.reg_iff t (repeated x)
  sections t _ _ x := G.sections t (repeated x)
  eval t _ ω _ x := G.eval t ω (repeated x)
  squareGen t _ x := G.squareGen t (repeated x)
  squareLoc v t _ x := G.squareLoc v t (repeated x)
  squareFiber ω t _ x := G.squareFiber ω t (repeated x)
  pairLaw t _ x y := G.pairLaw t (repeated x) (repeated y)
  level t _ x := G.level t (repeated x)
  genLaw t _ x y := G.genLaw t (repeated x) (repeated y)
  fiberLaw t _ ω _ x y := G.fiberLaw t ω (repeated x) (repeated y)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

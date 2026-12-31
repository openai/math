module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Sky
public import OAI.NumberTheory.Langlands.EN.PullWorld

/-! # Repeating the labels in a sky -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

open EN

variable {K L : LabelKit} {R : Arith}

/-- Restrict to labels in the given kit along repetition. -/
@[instance_reducible]
def pull (N : Sky L R) (F : KitFun K L) : Sky K R where
  gen := N.gen.pull F
  height x := N.height (repeated x)
  loc v := (N.loc v).pull F
  fiber ω := (N.fiber ω).pull F
  sun v := (N.sun v).pull F
  fiberSun ω := (N.fiberSun ω).pull F
  res {_} w {_} x := N.res w (repeated x)
  reg x := N.reg (repeated x)
  eval {_} ω {_} x := N.eval ω (repeated x)

theorem world_pull (N : Sky L R) (F : KitFun K L) {V} (f : V → R.Place) :
    (N.pull F).world f = (N.world f).pull F := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

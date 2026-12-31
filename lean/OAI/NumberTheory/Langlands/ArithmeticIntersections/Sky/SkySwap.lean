module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Sky
public import OAI.NumberTheory.Langlands.EN.SwapBound

/-! # Swap tests in the skies -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

open EN

variable {K : LabelKit} {R : Arith}

class Swap (N : Sky K R) : Prop where
  gen : SwapBound N.gen
  loc (v) : SwapBound (N.loc v)
  fiber {v : R.Place} (ω : v.Eval) : SwapBound (N.fiber ω)

variable (N : Sky K R) [N.Swap]

theorem swap_gen : SwapBound N.gen := Swap.gen

theorem swap_loc (v) : SwapBound (N.loc v) := Swap.loc v

theorem swap_fiber {v : R.Place} (ω : v.Eval) : SwapBound (N.fiber ω) := Swap.fiber ω

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

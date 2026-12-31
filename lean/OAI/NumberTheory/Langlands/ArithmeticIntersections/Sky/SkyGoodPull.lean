module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Blue.SkyBlue
import OAI.NumberTheory.Langlands.EN.SwapBound.PullSwapBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.GroupedPull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyPull
import OAI.NumberTheory.Langlands.EN.PullGoodWorld
import OAI.NumberTheory.Langlands.EN.EvalGood.EvalPull

/-! # Sky axioms after repetitions -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

open EN

variable {K L : LabelKit} {R : Arith} {N : Sky L R}

instance [N.Good] (F : KitFun K L) : (N.pull F).Good where
  good_world f h := by
    have := N.good_world f h
    exact inferInstanceAs (GoodWorld ((N.world f).pull F))
  evalGood v := (N.evalGood v).pull F
  reg_sun v _ x := Good.reg_sun v (repeated x)
  eval_sun ω _ x := Good.eval_sun ω (repeated x)
  dense_finite A := Good.dense_finite (N := N) (F A)
  detect v _ x y h := N.detect v (x := repeated x) (y := repeated y) h

instance [N.Swap] (F : KitFun K L) : (N.pull F).Swap where
  gen := SwapBound.pull N.swap_gen F
  loc v := SwapBound.pull (N.swap_loc v) F
  fiber ω := SwapBound.pull (N.swap_fiber ω) F

instance [N.Blue] (F : KitFun K L) : (N.pull F).Blue := {}

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

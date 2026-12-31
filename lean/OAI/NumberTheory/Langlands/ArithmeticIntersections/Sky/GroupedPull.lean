module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyPull

/-! # Pullback of grouped skies -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

open EN

variable {K L : LabelKit} {R : Arith}
  {N : Sky L R} {v w : R.Place}

theorem Restricts.pull (h : N.Restricts v w) (F : KitFun K L) :
    (N.pull F).Restricts v w where
  sun x := h.sun (repeated x)
  zero A := h.zero (F A)
  push e x := h.push (F.gate e) (repeated x)
  tens {A B} x y := (h.push (F.mul A B) _).trans (congrArg _ (h.tens (repeated x) (repeated y)))
  warm x := h.warm (repeated x)
  reg hx := h.reg hx
  eval ω _ x y hx hy := h.eval ω (x := repeated x) (y := repeated y) hx hy

instance [N.Grouped] (F : KitFun K L) : (N.pull F).Grouped where
  restricts h := (N.restricts h).pull F
  res_self x := Grouped.res_self (repeated x)
  res_res hv hw _ x := Grouped.res_res hv hw (repeated x)
  dist_sq hg _ x y := Grouped.dist_sq hg (repeated x) (repeated y)
  exists_state hg _ x := Grouped.exists_state hg (fun i => repeated (x i))
  reg_of_parts hg _ x := Grouped.reg_of_parts hg (repeated x)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

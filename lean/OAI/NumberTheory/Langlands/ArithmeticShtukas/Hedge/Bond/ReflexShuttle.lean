module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Reflex
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Shuttle

/-!
# The reversed embedding gives a shuttle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
open ArithmeticIntersections Arith FundamentalCurve

variable {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R} {T : Tower B} {ξ : Back T E}

theorem Bond.shuttle (h : Bond r T ξ) :
    Shuttle (T := turn T ξ) (U := T) id h.full.2.neg where
  full X Y := (anode_ff _ X Y).surjective
  ess := anode_ess _
  clock _ := rfl
  surj := h.full.2.neg_surj
  moves z _ p := h.full.2.neg_act z p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Bond.ReflexShuttle

/-!
# Either direction for a bonded translation (companion to Bond.shuttle)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open scoped Ac
open ArithmeticIntersections FundamentalCurve WireSys

variable {E B : Base} [E.Valid] [B.Valid] {r : Arith.Reversal E.R B.R}
  {T : Tower E} {ξ : Back T B}

theorem Bond.forward (h : Bond r T ξ) :
    Shuttle (T := T) (U := turn T ξ) id h.full.1.neg where
  full X Y := (anode_ff _ X Y).surjective
  ess := anode_ess _
  clock _ := rfl
  surj := h.full.1.neg_surj
  moves z _ p := h.full.1.neg_act z p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

module

public import OAI.NumberTheory.Langlands.WireOp
public import OAI.NumberTheory.Langlands.WireSys.UL

/-!
# Opposite ultraproduct
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open scoped Ac

open WireSys

variable {C : Ac} [Tensor C] {I : Type*} {U : UFrame I}
  {S : I → WireSys C} {T : WireSys C}

def opUL (Q : UL U S T) : UL U (fun i => (S i).op) T.op where
  cls := Q.cls
  surj := Q.surj
  tendsto_len {X} p := (Q.tendsto_mass X.unop).sub (Q.tendsto_rk p)
  cls_top := Q.cls_bot
  cls_bot := Q.cls_top
  cls_sup := Q.cls_inf
  cls_inf := Q.cls_sup
  cls_map f := Q.cls_pre f.unop
  cls_pre f := Q.cls_map f.unop
  cls_cyl Y := Q.cls_cyl Y.unop

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Full
public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor

/-!
# Realizing a full pricing in an arithmetic

API for Paper 1. Closure `.WrapClosure`, `wrapAPI`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C}

/-- Realization of a pricing in an arithmetic. All symbols are realized as forms;
the base symbols give a tensor functor on `C`. -/
structure Realization (P : Pricing S W) (R : Arith) where
  F : TFun C R.B
  gen : (F.seq R.genT).SubquotDense
  e : W.Emb (R.wireOver F)
  surj : e.Surjective
  d_base (X : C) (p : W.pred X) :
    Bundle.d (F X) (e p) = P.degree (S.base X) p
  form {X} : S.sym X → Form (R.gen (F X))
  d_form {X} (x : S.sym X) (p : W.pred X) :
    (form x).d (e p) = P.degree x p
  form_base (X) : form (S.base X) = R.genForm (F X)
  form_sum {X Y} (x : S.sym X) (y : S.sym Y) :
    form (S.sum x y) = ((form x).bip (form y)).reframe ((F.seq R.genT).bipIso X Y).symm
  form_tensor {X Y} (x : S.sym X) (y : S.sym Y) :
    form (S.tensor x y) = ((form x).tensor (form y)).reframe ((F.seq R.genT).mul X Y)
  form_match {X Y} {x : S.sym X} {y : S.sym Y} {i : IsoA X Y} (h : S.Match i x y) :
    (form x).reframe ((F.seq R.genT).iso i) = form y

class WrapAPI : Prop where
  realize {C : Ac.{0}} [Tensor C] [QLinear C] {S : Symbols C} {W : WireSys C}
      [W.Complete] (P : Pricing S W) (hP : P.Full) :
      ∃ R, Full R ∧ Trimmed R ∧ Nonempty (Realization P R)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

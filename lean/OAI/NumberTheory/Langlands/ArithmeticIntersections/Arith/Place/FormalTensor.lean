module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormalF
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TailMul
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TailTensorInst
public import OAI.NumberTheory.Langlands.FB.FBTensor

/-!
# Formal completion as tensor functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [SlopeTensor R] (v : Place R) [v.Central]

def formalMul (X Y : R.C) [IsBundle X] [IsBundle Y] :
    IsoA (v.formalObj X ⊗ₒ v.formalObj Y) (v.formalObj (X ⊗ₒ Y)) :=
  FB.mkIso (fun d => v.torsSub.liftIso (v.tailMul d X Y)) (fun h => v.tailDrop_mul h X Y)

@[instance_reducible] def formalT : TFun R.B (FB v.Tors) where
  toAF := v.formalF
  mul X Y := v.formalMul (R.obj X) (R.obj Y)
  unit := IsoA.refl _
  mul_nat f g := FB.ext fun d => (v.tailST d).mul_nat (R.obj.map f) (R.obj.map g)
  assoc X Y Z := FB.ext fun d => (v.tailST d).assoc (R.obj X) (R.obj Y) (R.obj Z)
  braid X Y := FB.ext fun d => (v.tailST d).braid (R.obj X) (R.obj Y)
  lunit X := by
    apply (tLUnit (v.formalF X)).inv_isIso.cancel_left.mp
    erw [IsoA.inv_hom, IsoA.refl_hom, tMap_aid, Mor.aid_seq]
    exact FB.ext fun d => v.tailMul_lunit d (R.obj X)
  runit X := by
    apply (tRUnit (v.formalF X)).inv_isIso.cancel_left.mp
    erw [IsoA.inv_hom, IsoA.refl_hom, tMap_aid, Mor.aid_seq]
    exact FB.ext fun d => v.tailMul_runit d (R.obj X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

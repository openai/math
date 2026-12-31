module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Formal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat

/-!
# The formal completion functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} (v : R.Place) [v.Central]

instance (X : R.B) : IsBundle (R.obj X) := Bundle.isBundle X

namespace Place

@[instance_reducible] def formalF : AF R.B (FB v.Tors) where
  obj X := v.formalObj (R.obj X)
  map f := v.formalMap (R.obj.map f)
  map_aid X := v.formalMap_aid (R.obj X)
  map_seq f g := v.formalMap_seq (R.obj.map f) (R.obj.map g)
  map_add f g := FB.ext fun d => (v.tailT d).map_add (R.obj.map f) (R.obj.map g)

end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

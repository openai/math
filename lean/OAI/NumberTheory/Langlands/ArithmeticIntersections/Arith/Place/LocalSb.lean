module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalCat

/-!
# Local subobjects

`v.forgetSb` forgets the locality proof and has an inverse.
Membership is definitionally preserved in both directions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) {X : v.Tors}

@[instance_reducible] def forgetSb : Sb X ≃o Sb (v.forget X) where
  toFun S := ⟨S.has, by
    obtain ⟨Y,f,h⟩ := S.isSb
    exact ⟨v.forget Y, v.forget.map f, h⟩⟩
  invFun T := ⟨T.has, by
    have h := (v.forget_local X).of_monic T.incl_monic
    refine ⟨⟨T.obj,h⟩, T.incl, fun x => ?_⟩
    change x ∈ T ↔ x ∈ T.incl.range
    rw [T.range_incl]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem forget_sub (S : Sb X) : v.forget.sub S = v.forgetSb S :=
  congrArg v.forgetSb S.range_incl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

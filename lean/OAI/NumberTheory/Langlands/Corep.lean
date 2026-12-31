module

public import OAI.NumberTheory.Langlands.AbelConcrete

/-!
# Universal chase in an additive category

To check any identity of morphisms in an additive category, it suffices to check
on elements of each `ModelA`. Thus the element-chase toolkit (`simp only [pp_chase]`,
see `ModelA.Pair`) is available also in the purely additive setting.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands
open scoped Ac

universe u

variable {C : Ac.{u}} {X Y : C}

/-- A corepresentable model. -/
def ModelA.corep (X : C) : ModelA C where
  El := Mor X
  act f := {
    toFun := (· ≫ₐ f)
    map_zero' := Mor.zero_seq ..
    map_add' _ _ := Mor.add_seq ..
  }
  act_aid v := Mor.seq_aid v
  act_seq _ _ _ := (Mor.seq_assoc ..).symm
  act_add _ _ _ := Mor.seq_add ..

/-- To show `f = g`, it suffices to check on elements in all models. -/
theorem Mor.model_ext {f g : Mor X Y}
    (h : ∀ M : ModelA.{u,u} C, ∀ v, M.act f v = M.act g v) : f = g :=
  (aid_seq f).symm.trans ((h (.corep X) (aid X)).trans (aid_seq g))

end OAI.NumberTheory.Langlands

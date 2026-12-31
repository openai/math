module

public import OAI.NumberTheory.Langlands.FRep.FRepOp
public import Mathlib.RepresentationTheory.Invariants

/-!
# Invariants and maps from the unit
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

/-- Invariants as maps from the unit. -/
def homOne : (1 : FRep k G).Hom X ≃ₗ[k] X.ρ.invariants where
  toFun f := ⟨f (1 : k), fun g => (f.comm g (1 : k)).symm⟩
  invFun x := Hom.mk' _ _ (LinearMap.toSpanSingleton k X x.val) fun g a => by
    change (show k from a) • x.val = X.ρ g ((show k from a) • x.val)
    rw [map_smul, x.property g]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext
    exact one_smul k _
  right_inv x := Subtype.ext (one_smul k x.val)

@[simp] theorem homOne_val (f) : (X.homOne f).val = f (1 : k) := rfl

@[simp] theorem homOne_symm_apply (x) (a : k) : X.homOne.symm x a = a • x.val := rfl

theorem homDim_one : (1 : FRep k G).homDim X = Module.finrank k X.ρ.invariants :=
  X.homOne.finrank_eq

end OAI.NumberTheory.Langlands.FRep

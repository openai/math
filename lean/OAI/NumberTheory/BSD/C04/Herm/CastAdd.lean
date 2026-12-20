module
public import OAI.NumberTheory.BSD.C04.Herm.Defs

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Herm

variable {ι R : Type*} (S : Type*) [CommRing R] [StarRing R]
  [Ring S] [StarRing S] [Algebra R S] [StarModule R S]

/-- Bundled additive cast. -/
def castAdd : Herm ι R →+ Herm ι S where
  toFun := cast S
  map_zero' := by ext; simp
  map_add' A B := by ext; simp

@[simp] theorem castAdd_apply (A : Herm ι R) : castAdd S A = A.cast S := rfl

@[simp] theorem cast_self (A : Herm ι R) : A.cast R = A := by ext; simp

theorem castAdd_self : castAdd R = AddMonoidHom.id (Herm ι R) :=
  AddMonoidHom.ext cast_self

end OAI.NumberTheory.BSD.Herm

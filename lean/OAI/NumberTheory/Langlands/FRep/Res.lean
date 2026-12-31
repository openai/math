module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.NumberTheory.Langlands.GaloisMap

/-!
# Restriction of Galois representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k K L : Type} [Field k] [Field K] [Field L]
  (X : FRep k (AbsGal K)) (f : ClosureHom K L)

/-- Restriction along an embedding of fields, with specified choice on algebraic closures. -/
@[instance_reducible]
def galRes : FRep k (AbsGal L) :=
  X.comp f.galMap.toMonoidHom

theorem ρ_galRes (g : AbsGal L) :
    (X.galRes f).ρ g = X.ρ (f.galMap g) := rfl

@[simp] theorem dim_galRes : (X.galRes f).dim = X.dim := rfl

theorem char_galRes (g : AbsGal L) :
    (X.galRes f).char g = X.char (f.galMap g) := rfl

theorem roots_galRes (g : AbsGal L) :
    (X.galRes f).roots g = X.roots (f.galMap g) := rfl

end OAI.NumberTheory.Langlands.FRep

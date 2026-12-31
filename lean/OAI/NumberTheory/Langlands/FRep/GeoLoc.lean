module

public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.PlacesGalois

/-!
# Localization at finite places
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {k : Type} [Field k]
  (X : FRep k (AbsGal F)) (v : FinPlace F)

/-- Restriction to a local Galois group (specific choices). -/
@[instance_reducible]
def loc : FRep k (AbsGal v.Comp) := X.galRes v.loc

theorem ρ_loc (g : AbsGal v.Comp) :
    (X.loc v).ρ g = X.ρ (v.loc.galMap g) := rfl

@[simp] theorem dim_loc : (X.loc v).dim = X.dim := rfl

theorem char_loc (g : AbsGal v.Comp) :
    (X.loc v).char g = X.char (v.loc.galMap g) := rfl

theorem roots_loc (g : AbsGal v.Comp) :
    (X.loc v).roots g = X.roots (v.loc.galMap g) := rfl

end OAI.NumberTheory.Langlands.FRep

module

public import OAI.NumberTheory.Langlands.AG.SmoothDefs
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Smooth proper varieties

Over a ring, using the project's functor-of-points AG foundations. No connectedness or pure-dimension condition here.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

abbrev spec (R : Type) [CommRing R] : Space ℤ :=
  Spec (.of ℤ R)

/-- A smooth proper scheme over a ring. -/
structure Var (R : Type) [CommRing R] where
  obj : Over (spec R)
  smooth : Smooth obj.hom
  proper : Proper obj.hom

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Bridge for unbundled ring maps. -/
abbrev sp (f : R →+* S) : spec S ⟶ spec R :=
  Spec.map (CommAlgCat.ofHom f.toIntAlgHom)

lemma sp_id : sp (RingHom.id R) = 𝟙 _ := rfl

lemma sp_comp (f : R →+* S) (g : S →+* T) :
    sp (g.comp f) = sp g ≫ sp f := rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

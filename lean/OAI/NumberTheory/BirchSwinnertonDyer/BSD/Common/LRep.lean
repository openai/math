module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Lattice coefficients

Full subcategory of p-adic lattices and the functor giving the tower of
reductions (on lattices, these are discrete and finite).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Opposite

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]

namespace CRep

variable {X Y Z : CRep ℤ_[p] G}
  [IsModuleTopology ℤ_[p] X]
  [IsModuleTopology ℤ_[p] Y]
  [IsModuleTopology ℤ_[p] Z]

variable (X) in
abbrev modTower : ℕᵒᵖ ⥤ CRep ℤ_[p] G where
  obj n := X.modPow n.unop
  map f := X.modPowDesc (leOfHom f.unop)
  map_id n := X.modPowDesc_refl n.unop
  map_comp f g := (X.modPowDesc_comp (leOfHom g.unop) (leOfHom f.unop)).symm

abbrev Hom.onModTower (f : X ⟶ Y) : X.modTower ⟶ Y.modTower where
  app n := f.modPow n.unop
  naturality _ _ i := modPowDesc_natural f (leOfHom i.unop)

lemma StrictSES.modPow {f : X ⟶ Y} {g : Y ⟶ Z}
    [Module.IsTorsionFree ℤ_[p] Z] (h : StrictSES f g) (n : ℕ) :
    StrictSES (f.modPow n) (g.modPow n) :=
  .of_discrete
    (modPow_injective f g h.exact h.injective n)
    (modPow_exact f g h.exact h.surjective n)
    (modPow_surjective g h.surjective n)

end CRep

variable (p G)

/-- A p-adic representation is a lattice coefficient if it is a finite free
module with the usual topology. -/
def latticeCoeff : ObjectProperty (CRep ℤ_[p] G) :=
  fun X ↦ IsModuleTopology ℤ_[p] X ∧ Module.Finite ℤ_[p] X ∧ Module.Free ℤ_[p] X

/-- Lattice coefficients. -/
abbrev LRep := (latticeCoeff p G).FullSubcategory

namespace LRep

variable {p G}

instance (M : LRep p G) : IsModuleTopology ℤ_[p] M.obj := M.property.1
instance (M : LRep p G) : Module.Finite ℤ_[p] M.obj := M.property.2.1
instance (M : LRep p G) : Module.Free ℤ_[p] M.obj := M.property.2.2

abbrev of (M : CRep ℤ_[p] G)
    [h₁ : IsModuleTopology ℤ_[p] M]
    [h₂ : Module.Finite ℤ_[p] M] [h₃ : Module.Free ℤ_[p] M] :
    LRep p G :=
  ⟨M, h₁, h₂, h₃⟩

variable (p G)

abbrev forget := (latticeCoeff p G).ι

abbrev modTower : LRep p G ⥤ ℕᵒᵖ ⥤ CRep ℤ_[p] G where
  obj M := M.obj.modTower
  map f := f.hom.onModTower
  map_id M := NatTrans.ext (funext fun n ↦ CRep.modPow_id (X := M.obj) n.unop)
  map_comp f g := NatTrans.ext (funext fun n ↦ CRep.modPow_comp f.hom g.hom n.unop)

instance : (modTower p G).Additive where
  map_add := by
    intro _ _ f g
    exact NatTrans.ext (funext fun n ↦ CRep.modPow_add f.hom g.hom n.unop)


abbrev modPow (n : ℕ) : LRep p G ⥤ CRep ℤ_[p] G where
  obj M := M.obj.modPow n
  map f := f.hom.modPow n
  map_id M := CRep.modPow_id (X := M.obj) n
  map_comp f g := CRep.modPow_comp f.hom g.hom n

instance (n : ℕ) : (modPow p G n).Additive where
  map_add := by
    intro _ _ f g
    exact CRep.modPow_add f.hom g.hom n

abbrev toModPow (n : ℕ) : forget p G ⟶ modPow p G n where
  app M := M.obj.toModPow n
  naturality _ _ f := (CRep.toModPow_natural f.hom n).symm

variable {G} {H : Type} [Group H] [TopologicalSpace H]

abbrev resFunctor (φ : H →ₜ* G) : LRep p G ⥤ LRep p H where
  obj M := of (M.obj.res φ)
  map f := ⟨f.hom.res φ⟩

instance (φ : H →ₜ* G) : (resFunctor p φ).Additive where
  map_add := by intros; rfl

variable {p}

abbrev res (M : LRep p G) (φ : H →ₜ* G) := (resFunctor p φ).obj M

end LRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.NumberTheory.Langlands.IsBCTensor
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Scalar extension of representations

Basic functoriality, towers, dimension/character/determinant.

The `baseChange` API is best suited for low-level work with tensors; the
`map` API (along an explicit homomorphism of fields) supports much of
the same high-level reasoning and is more convenient for iterated scalar
extensions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {k l m : Type} {G : Type*} [Field k] [Field l] [Field m] [Group G]
  (X Y Z : FRep k G)

section Algebra

variable (l) [Algebra k l]

theorem map_algebraMap :
    X.map (algebraMap k l) = X.baseChange l := by
  have h : (algebraMap k l).toAlgebra = (inferInstance : Algebra k l) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  unfold map
  rw [h]

theorem ρ_baseChange (g : G) : (X.baseChange l).ρ g = (X.ρ g).baseChange l := rfl

theorem ρ_baseChange_tmul (g : G) (c : l) (x : X) :
    (X.baseChange l).ρ g (c ⊗ₜ[k] x) = c ⊗ₜ[k] X.ρ g x :=
  LinearMap.baseChange_tmul _ _ _

@[simp] theorem dim_baseChange : (X.baseChange l).dim = X.dim :=
  Module.finrank_baseChange

@[simp] theorem char_baseChange (g : G) :
    (X.baseChange l).char g = algebraMap k l (X.char g) :=
  LinearMap.trace_baseChange _ _

@[simp] theorem det_baseChange (g : G) :
    (X.baseChange l).det g = algebraMap k l (X.det g) :=
  LinearMap.det_baseChange _

/-- Canonical map to the scalar extension. -/
def toBaseChange : X →ₛₗ[algebraMap k l] X.baseChange l :=
  extendSL k l X

theorem isBC_toBaseChange : IsBC (X.toBaseChange l) :=
  isBC_extendSL _ _ _

@[simp] theorem ρ_toBaseChange (g : G) (x : X) :
    (X.baseChange l).ρ g (X.toBaseChange l x) = X.toBaseChange l (X.ρ g x) :=
  X.ρ_baseChange_tmul l g 1 x

variable {X Y Z}

/-- Extend an intertwiner. -/
def Hom.baseChange (f : X.Hom Y) : (X.baseChange l).Hom (Y.baseChange l) :=
  ⟨f.toLinearMap.baseChange l, fun g => by
    rw [ρ_baseChange, ρ_baseChange,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, f.isIntertwining']⟩

theorem Hom.baseChange_tmul (f : X.Hom Y) (c : l) (x : X) :
    f.baseChange l (c ⊗ₜ[k] x) = c ⊗ₜ[k] f x :=
  LinearMap.baseChange_tmul _ _ _

@[simp] theorem Hom.baseChange_toBaseChange (f : X.Hom Y) (x : X) :
    f.baseChange l (X.toBaseChange l x) = Y.toBaseChange l (f x) :=
  f.baseChange_tmul l 1 x

/-- Extend an isomorphism. -/
def Equiv.baseChange (e : X.Equiv Y) : (X.baseChange l).Equiv (Y.baseChange l) :=
  .mk (e.toLinearEquiv.baseChange k l X Y)
    (Hom.baseChange l e.toIntertwiningMap).isIntertwining'

theorem Equiv.baseChange_tmul (e : X.Equiv Y) (c : l) (x : X) :
    e.baseChange l (c ⊗ₜ[k] x) = c ⊗ₜ[k] e x :=
  Hom.baseChange_tmul l e.toIntertwiningMap c x

@[simp] theorem Equiv.baseChange_toBaseChange (e : X.Equiv Y) (x : X) :
    e.baseChange l (X.toBaseChange l x) = Y.toBaseChange l (e x) :=
  e.baseChange_tmul l 1 x

theorem Iso.baseChange : X.Iso Y → (X.baseChange l).Iso (Y.baseChange l)
  | ⟨e⟩ => ⟨e.baseChange l⟩

end Algebra

section RingHom

variable (σ : k →+* l)

@[simp] theorem dim_map : (X.map σ).dim = X.dim :=
  letI := σ.toAlgebra
  X.dim_baseChange l

@[simp] theorem char_map (g : G) : (X.map σ).char g = σ (X.char g) :=
  letI := σ.toAlgebra
  X.char_baseChange l g

@[simp] theorem det_map (g : G) : (X.map σ).det g = σ (X.det g) :=
  letI := σ.toAlgebra
  X.det_baseChange l g

/-- Canonical map to the scalar extension. -/
def toMap : X →ₛₗ[σ] X.map σ :=
  letI := σ.toAlgebra
  X.toBaseChange l

theorem isBC_toMap : IsBC (X.toMap σ) :=
  letI := σ.toAlgebra
  X.isBC_toBaseChange l

@[simp] theorem ρ_toMap (g : G) (x : X) :
    (X.map σ).ρ g (X.toMap σ x) = X.toMap σ (X.ρ g x) :=
  letI := σ.toAlgebra
  X.ρ_toBaseChange l g x

variable {X Y Z}

/-- Extend an intertwiner. -/
def Hom.map (f : X.Hom Y) : (X.map σ).Hom (Y.map σ) :=
  letI := σ.toAlgebra
  f.baseChange l

@[simp] theorem Hom.map_toMap (f : X.Hom Y) (x : X) :
    f.map σ (X.toMap σ x) = Y.toMap σ (f x) :=
  letI := σ.toAlgebra
  f.baseChange_toBaseChange l x

/-- Extend an isomorphism. -/
def Equiv.map (e : X.Equiv Y) : (X.map σ).Equiv (Y.map σ) :=
  letI := σ.toAlgebra
  e.baseChange l

@[simp] theorem Equiv.map_toMap (e : X.Equiv Y) (x : X) :
    e.map σ (X.toMap σ x) = Y.toMap σ (e x) :=
  Hom.map_toMap σ e.toIntertwiningMap x

theorem Iso.map : X.Iso Y → (X.map σ).Iso (Y.map σ)
  | ⟨e⟩ => ⟨e.map σ⟩

variable {σ} {W : FRep l G} (i : X →ₛₗ[σ] W)
  (hi : ∀ g x, i (X.ρ g x) = W.ρ g (i x))

include hi in
/-- Extend a semilinear intertwiner to a linear one. -/
def liftMap : (X.map σ).Hom W :=
  ⟨(X.isBC_toMap σ).lift i, fun g => (X.isBC_toMap σ).ext fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ρ_toMap,
      IsBC.lift_apply, IsBC.lift_apply, hi]⟩

@[simp] theorem liftMap_toMap (x : X) :
    liftMap i hi (X.toMap σ x) = i x :=
  (X.isBC_toMap σ).lift_apply i x

include hi in
/-- A base-change presentation specifies an isomorphism. -/
def equivMap (h : IsBC i) : (X.map σ).Equiv W :=
  .mk ((X.isBC_toMap σ).compare h) (liftMap i hi).isIntertwining'

@[simp] theorem equivMap_toMap (h : IsBC i) (x : X) :
    equivMap i hi h (X.toMap σ x) = i x :=
  (X.isBC_toMap σ).compare_apply h x

include hi in
theorem iso_map_of_isBC (h : IsBC i) : (X.map σ).Iso W :=
  ⟨equivMap i hi h⟩

end RingHom

section Towers

theorem map_id : (X.map (RingHom.id k)).Iso X :=
  iso_map_of_isBC LinearMap.id (fun _ _ => rfl) .id

theorem map_map (σ : k →+* l) (τ : l →+* m) :
    ((X.map σ).map τ).Iso (X.map (τ.comp σ)) := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  exact (iso_map_of_isBC (((X.map σ).toMap τ).comp (X.toMap σ))
    (by simp) (((X.map σ).isBC_toMap τ).comp (X.isBC_toMap σ))).symm

theorem baseChange_self : (X.baseChange k).Iso X := by
  rw [← map_algebraMap]
  exact X.map_id

variable (l m) [Algebra k l]

/-- Canonical comparison, convenient where `map_algebraMap` does not suffice. -/
def mapAlgebraMapEquiv :
    (X.map (algebraMap k l)).Equiv (X.baseChange l) :=
  equivMap _ (fun g x => (X.ρ_toBaseChange l g x).symm) (X.isBC_toBaseChange l)

@[simp] theorem mapAlgebraMapEquiv_toMap (x : X) :
    X.mapAlgebraMapEquiv l (X.toMap (algebraMap k l) x) = X.toBaseChange l x :=
  equivMap_toMap ..

theorem baseChange_baseChange [Algebra l m] [Algebra k m] [IsScalarTower k l m] :
    ((X.baseChange l).baseChange m).Iso (X.baseChange m) := by
  simpa only [← IsScalarTower.algebraMap_eq k l m, map_algebraMap] using
    X.map_map (algebraMap k l) (algebraMap l m)

end Towers

section Functor

theorem Hom.ext_baseChange {X : FRep k G} [Algebra k l] {W : FRep l G}
    {f g : (X.baseChange l).Hom W}
    (h : ∀ x, f (X.toBaseChange l x) = g (X.toBaseChange l x)) : f = g :=
  Representation.IntertwiningMap.ext ((X.isBC_toBaseChange l).ext h)

theorem Hom.ext_map {X : FRep k G} {σ : k →+* l} {W : FRep l G}
    {f g : (X.map σ).Hom W} (h : ∀ x, f (X.toMap σ x) = g (X.toMap σ x)) : f = g :=
  Representation.IntertwiningMap.ext ((X.isBC_toMap σ).ext h)

variable {X Y Z}

section
variable (l) [Algebra k l]

theorem Hom.baseChange_id (X : FRep k G) :
    Hom.baseChange (X := X) (Y := X) l (.id _) = .id _ :=
  Representation.IntertwiningMap.ext LinearMap.baseChange_id

theorem Hom.baseChange_comp (g : Y.Hom Z) (f : X.Hom Y) :
    Hom.baseChange l (g.comp f) = (g.baseChange l).comp (f.baseChange l) :=
  Representation.IntertwiningMap.ext (LinearMap.baseChange_comp f.toLinearMap g.toLinearMap)

end

variable (σ : k →+* l)

theorem Hom.map_id (X : FRep k G) :
    Hom.map (X := X) (Y := X) σ (.id _) = .id _ :=
  letI := σ.toAlgebra
  Hom.baseChange_id l X

theorem Hom.map_comp (g : Y.Hom Z) (f : X.Hom Y) :
    Hom.map σ (g.comp f) = (g.map σ).comp (f.map σ) :=
  letI := σ.toAlgebra
  Hom.baseChange_comp l g f

end Functor

end OAI.NumberTheory.Langlands.FRep

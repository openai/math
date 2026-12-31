module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Topology.Defs.Basic

/-!
# Finite-dimensional representations

Shared core definitions for `FRep`. Throughout, scalars `k` and vector spaces live
in `Type`, the group in arbitrary `Type u`. Bundled version of Mathlib's unbundled
`Representation`, kept lightweight to ease frequent constructions.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace OAI.NumberTheory.Langlands

noncomputable section

/-- A (small) finite-dimensional representation. -/
structure FRep (k : Type) (G : Type u) [Field k] [Group G] where
  /-- Underlying vector space. -/
  V : Type
  [add : AddCommGroup V]
  [module' : Module k V]
  [finite : FiniteDimensional k V]
  /-- The action. -/
  ρ : Representation k G V

namespace FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

attribute [instance] add module' finite

instance : CoeSort (FRep k G) Type := ⟨V⟩

attribute [coe] V

initialize_simps_projections FRep (-add, -module', -finite)

/-- Bundle a representation. -/
abbrev of {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) : FRep k G :=
  ⟨W, ρ⟩

/-- Dimension. -/
def dim : ℕ := Module.finrank k X

/-- An intertwining linear map. -/
abbrev Hom := X.ρ.IntertwiningMap Y.ρ

/-- An intertwining linear equivalence. -/
abbrev Equiv := X.ρ.Equiv Y.ρ

/-- Isomorphic. -/
def Iso : Prop := Nonempty (X.Equiv Y)

section
variable {X Y Z}

theorem Equiv.iso (e : X.Equiv Y) : X.Iso Y := ⟨e⟩

@[refl, simp] theorem Iso.refl (X : FRep k G) : X.Iso X := ⟨.refl _⟩

@[symm] theorem Iso.symm : X.Iso Y → Y.Iso X
  | ⟨e⟩ => ⟨e.symm⟩

theorem Iso.trans : X.Iso Y → Y.Iso Z → X.Iso Z
  | ⟨e⟩, ⟨f⟩ => ⟨e.trans f⟩

instance : Trans (@Iso k G _ _) Iso Iso := ⟨Iso.trans⟩

end

/-- Embeds as a subrepresentation (up to isomorphism). -/
def Embeds : Prop := ∃ f : X.Hom Y, Function.Injective f

variable {X Y Z} in
/-- Short exact. -/
structure ShortExact (i : X.Hom Y) (p : Y.Hom Z) : Prop where
  injective : Function.Injective i
  surjective : Function.Surjective p
  exact : Function.Exact i p

/-- Dimension of the intertwiner space. -/
def homDim := Module.finrank k (X.Hom Y)

/-- Exists a short exact sequence 0 → X → Y → Z → 0. -/
def SES : Prop :=
  ∃ (i : X.Hom Y) (p : Y.Hom Z), ShortExact i p

/-- Subrepresentations. -/
abbrev Subrep := Subrepresentation X.ρ

/-- Irreducible. Defeq `Representation.IsIrreducible`. -/
def Simple : Prop := IsSimpleOrder X.Subrep

/-- Completely reducible. Defeq `Representation.IsSemisimpleRepresentation`. -/
def Semisimple : Prop := ComplementedLattice X.Subrep

/-- A subrepresentation regarded as a bundled representation. -/
@[instance_reducible]
def sub (S : X.Subrep) : FRep k G := of S.toRepresentation

/-- Quotient representation. -/
@[instance_reducible]
def quot (S : X.Subrep) : FRep k G := of (X.ρ.quotient S.toSubmodule S.apply_mem_toSubmodule)

/-- X arises as a quotient of a subrepresentation of Y. -/
def IsSubquotient : Prop :=
  ∃ (S : Y.Subrep) (f : (Y.sub S).Hom X), Function.Surjective f

/-- Character. -/
def char (g : G) : k := LinearMap.trace k X (X.ρ g)

/-- Characteristic polynomial. -/
def charpoly (g : G) : Polynomial k := LinearMap.charpoly (X.ρ g)

/-- Reciprocal characteristic polynomial. Reciprocal Euler factor at Frobenius. -/
def euler (g : G) : Polynomial k := (X.charpoly g).reverse

/-- Multiset of eigenvalues in the base field with algebraic multiplicity. -/
def roots (g : G) : Multiset k := (X.charpoly g).roots

/-- Determinant character. -/
def det : G →* k := LinearMap.det.comp X.ρ

/-- Continuous representation, tested on all scalar matrix coefficients. -/
def IsContinuous [TopologicalSpace k] [TopologicalSpace G] : Prop :=
  ∀ (x : X) (f : X →ₗ[k] k), Continuous (fun g : G => f (X.ρ g x))

/-- Restriction/pullback. -/
@[instance_reducible]
def comp (f : H →* G) : FRep k H := of (X.ρ.comp f)

/-- Direct sum. -/
@[instance_reducible]
def prod : FRep k G := of (X.ρ.prod Y.ρ)

/-- Tensor product. -/
@[instance_reducible]
def tensor : FRep k G := of (X.ρ.tprod Y.ρ)

/-- Dual representation (contragredient). -/
@[instance_reducible]
def dual : FRep k G := of X.ρ.dual

/-- Internal Hom. -/
@[instance_reducible]
def linHom : FRep k G := of (X.ρ.linHom Y.ρ)

/-- Finite direct sum. -/
@[instance_reducible]
def pi {ι : Type} [Finite ι] (X : ι → FRep k G) : FRep k G := of (W := ∀ i, (X i).V) {
  toFun g := LinearMap.pi (fun i => (X i).ρ g ∘ₗ LinearMap.proj i)
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp
}

/-- Repeated direct sum. -/
@[instance_reducible]
def copies (n : ℕ) : FRep k G := pi (fun _ : Fin n => X)

variable (k G) in
/-- Trivial action on W. -/
@[instance_reducible]
def trivial (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W] : FRep k G :=
  of (Representation.trivial k G W)

instance : Zero (FRep k G) := ⟨trivial k G Unit⟩

instance : One (FRep k G) := ⟨trivial k G k⟩

/-- Twist by a character. -/
@[instance_reducible]
def twist (χ : G →* k) : FRep k G := of (W := X.V) {
  toFun g := χ g • X.ρ g
  map_one' := by simp
  map_mul' := by intros; simp [mul_smul]; exact smul_comm ..
}

/-- Character on k. -/
@[instance_reducible]
def line (χ : G →* k) : FRep k G := (1 : FRep k G).twist χ

variable (l) in
/-- Scalar extension in an algebra tower. -/
@[instance_reducible]
def baseChange [Algebra k l] : FRep l G :=
  of ((Module.End.baseChangeHom k l X).toMonoidHom.comp X.ρ)

/-- Scalar extension. -/
@[instance_reducible]
def map (f : k →+* l) : FRep l G :=
  letI := f.toAlgebra
  X.baseChange l

end FRep

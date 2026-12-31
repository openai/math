module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! Basic constructions for continuous monoid homomorphisms. -/

@[expose] public section

open Topology

variable {M N P A : Type*} [Monoid M] [TopologicalSpace M]
  [Monoid N] [TopologicalSpace N] [Monoid P] [TopologicalSpace P]

namespace OAI.NumberTheory.Langlands.SubmonoidClass
open _root_.SubmonoidClass

variable [SetLike A M] [SubmonoidClass A M]

/-- Canonical inclusion. -/
def subtypeₜ (s : A) : s →ₜ* M :=
  ⟨subtype s, continuous_subtype_val⟩

@[simp] lemma subtypeₜ_apply (s : A) (x : s) : subtypeₜ s x = (x : M) := rfl

@[simp] lemma subtypeₜ_toMonoidHom (s : A) :
    (subtypeₜ s).toMonoidHom = subtype s := rfl

end OAI.NumberTheory.Langlands.SubmonoidClass

/-- Canonical inclusion. -/
abbrev OAI.NumberTheory.Langlands.Submonoid.subtypeₜ (s : Submonoid M) := SubmonoidClass.subtypeₜ s

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Canonical inclusion. -/
abbrev OAI.NumberTheory.Langlands.Subgroup.subtypeₜ (s : Subgroup G) := SubmonoidClass.subtypeₜ s

/-- Canonical inclusion. -/
abbrev OAI.NumberTheory.Langlands.OpenSubgroup.subtypeₜ (s : OpenSubgroup G) := SubmonoidClass.subtypeₜ s

/-- Canonical inclusion. -/
abbrev OAI.NumberTheory.Langlands.ClosedSubgroup.subtypeₜ (s : ClosedSubgroup G) := SubmonoidClass.subtypeₜ s

namespace OAI.NumberTheory.Langlands.ContinuousMonoidHom
open _root_.ContinuousMonoidHom
open Langlands

section Restrict
variable [SetLike A N] [SubmonoidClass A N]
  (f : M →ₜ* N) (s : A) (h : ∀ x, f x ∈ s)

/-- Restrict codomain to a submonoid containing the image. -/
def codRestrict (h : ∀ x, f x ∈ s) : M →ₜ* s :=
  ⟨f.toMonoidHom.codRestrict s h, f.continuous.subtype_mk _⟩

@[simp] lemma codRestrict_apply_coe (x : M) : (f.codRestrict s h x : N) = f x := rfl

@[simp] lemma codRestrict_toMonoidHom :
    (f.codRestrict s h).toMonoidHom = f.toMonoidHom.codRestrict s h := rfl

end Restrict

/-- Lift a continuous monoid homomorphism along an embedding. -/
noncomputable def liftAlong (i : N →ₜ* P) (f : M →ₜ* P)
    (hi : IsEmbedding i) (hf : Set.range f ⊆ Set.range i) : M →ₜ* N := by
  let g x := Function.invFun i (f x)
  have hg x : i (g x) = f x := Function.invFun_eq (hf ⟨x, rfl⟩)
  exact {
    toFun := g
    map_one' := hi.injective (by rw [hg, map_one, map_one])
    map_mul' := fun x y => hi.injective (by rw [map_mul, hg, hg, hg, map_mul])
    continuous_toFun := hi.continuous_iff.mpr (f.continuous.congr (fun x => (hg x).symm))
  }

@[simp] lemma liftAlong_apply (i : N →ₜ* P) (f : M →ₜ* P)
    (hi : IsEmbedding i) (hf : Set.range f ⊆ Set.range i) (x : M) :
    i (liftAlong i f hi hf x) = f x :=
  Function.invFun_eq (hf ⟨x, rfl⟩)

end OAI.NumberTheory.Langlands.ContinuousMonoidHom

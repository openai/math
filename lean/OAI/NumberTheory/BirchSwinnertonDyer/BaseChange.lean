module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ops
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Base change on inertia invariants

If S is free over R then taking invariants commutes with base change:
expand in an R-basis of S. We apply this to the Frobenius characteristic
polynomial under field extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Representation
open _root_.Representation

open _root_.TensorProduct

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
variable (S : Type*) [CommRing S] [Algebra R S] (ρ : Representation R G V)

/-- Canonical base change map on invariants. -/
def baseChangeInvariantsMap :
    S ⊗[R] ρ.invariants →ₗ[S] (ρ.baseChange S).invariants :=
  (ρ.invariants.subtype.baseChange S).codRestrict _
    (by
      intro x g
      induction x with
      | tmul s v => simpa using congr(s ⊗ₜ[R] $(v.property g))
      | add x y hx hy => rw [map_add, map_add, hx, hy])

@[simp]
theorem baseChangeInvariantsMap_tmul (s : S) (x : ρ.invariants) :
    (ρ.baseChangeInvariantsMap S (s ⊗ₜ x)).val = s ⊗ₜ x.val := rfl

private lemma coord_map {W ι : Type*} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (b : Module.Basis ι R S) (f : V →ₗ[R] W) (x : S ⊗[R] V) (i : ι) :
    equivFinsuppOfBasisLeft b (f.baseChange S x) i = f (equivFinsuppOfBasisLeft b x i) := by
  induction x <;> simp_all

variable [Module.Free R S]

theorem baseChangeInvariantsMap_bijective :
    Function.Bijective (ρ.baseChangeInvariantsMap S) := by
  classical
  let b := Module.Free.chooseBasis R S
  constructor
  · intro x y h
    have he : ρ.invariants.subtype.baseChange S x = ρ.invariants.subtype.baseChange S y :=
      congrArg Subtype.val h
    apply (equivFinsuppOfBasisLeft b).injective
    refine Finsupp.ext fun i => ρ.invariants.injective_subtype ?_
    rw [← coord_map, ← coord_map, he]
  · rintro ⟨x,hx⟩
    let y := equivFinsuppOfBasisLeft b x
    have hy (i) : y i ∈ ρ.invariants := by
      intro g
      have e := coord_map S b (ρ g) x i
      rw [← baseChange_apply, hx g] at e
      exact e.symm
    let z : _ →₀ ρ.invariants := ⟨y.support, fun i => ⟨y i, hy i⟩, by simp [Subtype.ext_iff]⟩
    refine ⟨(equivFinsuppOfBasisLeft b).symm z, Subtype.ext ?_⟩
    change ρ.invariants.subtype.baseChange S _ = x
    apply (equivFinsuppOfBasisLeft b).injective
    refine Finsupp.ext fun i => ?_
    rw [coord_map, LinearEquiv.apply_symm_apply]
    rfl

/-- Invariants commute with free base change. -/
def baseChangeInvariants :
    S ⊗[R] ρ.invariants ≃ₗ[S] (ρ.baseChange S).invariants :=
  LinearEquiv.ofBijective _ (ρ.baseChangeInvariantsMap_bijective S)

@[simp]
theorem baseChangeInvariants_tmul (s : S) (x : ρ.invariants) :
    (ρ.baseChangeInvariants S (s ⊗ₜ x)).val = s ⊗ₜ x.val := rfl

end Representation

namespace BSD.Common

open TensorProduct
open scoped RepNotation

variable {R G V : Type*} [Field R] [Group G] [AddCommGroup V] [Module R V]
variable (S : Type*) [Field S] [Algebra R S] (ρ : Representation R G V) (I : Subgroup G)

/-- Inertia invariants commute with field extension. -/
def inertiaBaseChange :
    (inertiaRep ρ I).baseChange S ≃ᵣ inertiaRep (ρ.baseChange S) I :=
  .ofLinearEquiv ((ρ.pull I.subtype).baseChangeInvariants S)
    (by
      intro g x
      induction x with
      | tmul s v => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add])

/-- Characteristic polynomial on inertia invariants.
An abbreviation to avoid fragile `Module.Free` instance search at complex types. -/
abbrev inertiaCharpoly [FiniteDimensional R V] (g : Subgroup.normalizer (I : Set G)) : Polynomial R :=
  (inertiaRep ρ I g).charpoly

theorem charpoly_inertiaRep_baseChange [FiniteDimensional R V] (g) :
    inertiaCharpoly (ρ.baseChange S) I g =
      (inertiaCharpoly ρ I g).map (algebraMap R S) := by
  unfold inertiaCharpoly
  rw [← charpoly_rep_equiv (inertiaBaseChange S ρ I),
    Representation.baseChange_apply, LinearMap.charpoly_baseChange]

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

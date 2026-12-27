module

public import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# Rings embedded in a fixed ambient ring
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

/-- A ring embedded into B. (Implementation detail allowing encapsulation
of e.g. complicated subtype constructions.) -/
structure InRing (B : Type) [CommRing B] where
  R : Type
  [ring : CommRing R]
  [alg : Algebra R B]
  inj : Function.Injective (algebraMap R B)

attribute [instance] InRing.ring InRing.alg

namespace InRing

variable {B : Type} [CommRing B] (X : InRing B)

def range : Subring B := (algebraMap X.R B).range

lemma mem_range (y : B) : y ∈ X.range ↔ ∃ x : X.R, algebraMap _ B x = y :=
  Iff.rfl

lemma algebraMap_mem_range (x : X.R) : algebraMap _ B x ∈ X.range :=
  ⟨x,rfl⟩

lemma exists_range (s : Subring B) : ∃ X : InRing B, X.range = s := by
  refine ⟨{ R := s, inj := Subtype.val_injective }, ?_⟩
  ext x
  exact ⟨by rintro ⟨y,rfl⟩; exact y.property, fun hx => ⟨⟨_,hx⟩,rfl⟩⟩

instance [IsDomain B] : IsDomain X.R := X.inj.isDomain _
instance [CharZero B] : CharZero X.R := .of_module B

instance : FaithfulSMul X.R B :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr X.inj

instance (priority := 100) tower (A R : Type*) [CommRing A] [CommRing R]
    [Algebra A X.R] [Algebra A B] [IsScalarTower A X.R B]
    [Algebra R X.R] [Algebra R B] [IsScalarTower R X.R B]
    [Algebra A R] [IsScalarTower A R B] :
    IsScalarTower A R X.R := by
  refine .of_algebraMap_eq fun x => X.inj ?_
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

instance (priority := 100) faithful (A : Type*) [CommRing A]
    [Algebra A X.R] [Algebra A B] [IsScalarTower A X.R B] [FaithfulSMul A B] :
    FaithfulSMul A X.R := by
  rw [faithfulSMul_iff_algebraMap_injective]
  intro x y h
  apply (faithfulSMul_iff_algebraMap_injective A B).mp inferInstance
  rw [IsScalarTower.algebraMap_apply A X.R B x,
      IsScalarTower.algebraMap_apply A X.R B y, h]

def equivRange : X.R ≃+* X.range :=
  .ofBijective ((algebraMap X.R B).codRestrict _ X.algebraMap_mem_range)
    ⟨fun _ _ h => X.inj (congrArg Subtype.val h),
     by rintro ⟨_,x,rfl⟩; exact ⟨x,Subtype.ext rfl⟩⟩

section Lift

variable {A : Type*} [CommRing A]

@[no_expose] def lift (f : A →+* B) (h : ∀ x, f x ∈ X.range) : A →+* X.R :=
  X.equivRange.symm.toRingHom.comp (f.codRestrict _ h)

lemma algebraMap_lift (f : A →+* B) (h : ∀ x, f x ∈ X.range) (x) :
    algebraMap X.R B (X.lift f h x) = f x :=
  congrArg Subtype.val (X.equivRange.apply_symm_apply ⟨f x, h x⟩)

variable [Algebra A B]

abbrev algebra (h : ∀ x : A, algebraMap A B x ∈ X.range) : Algebra A X.R :=
  (X.lift (algebraMap A B) h).toAlgebra

lemma isTower (h : ∀ x : A, algebraMap A B x ∈ X.range) :
    letI := X.algebra h
    IsScalarTower A X.R B :=
  letI := X.algebra h
  .of_algebraMap_eq (fun x => (X.algebraMap_lift (algebraMap A B) h x).symm)

end Lift

section Action

variable {M : Type*} [Monoid M] [MulSemiringAction M B]
  (h : ∀ g : M, ∀ x ∈ X.range, g • x ∈ X.range)

def act (g : M) : X.R →+* X.R :=
  X.lift ((MulSemiringAction.toRingHom M B g).comp (algebraMap X.R B))
    (fun x => h g _ (X.algebraMap_mem_range x))

lemma algebraMap_act (g : M) (x : X.R) :
    algebraMap X.R B (X.act h g x) = g • algebraMap X.R B x :=
  X.algebraMap_lift _ _ _

abbrev action : MulSemiringAction M X.R where
  smul g x := X.act h g x
  one_smul x := X.inj (by change algebraMap _ _ (X.act h _ _) = _; rw [algebraMap_act, one_smul])
  mul_smul g g' x := by
    change X.act h (g * g') x = X.act h g (X.act h g' x)
    exact X.inj (by rw [algebraMap_act, algebraMap_act, algebraMap_act, mul_smul])
  smul_zero g := map_zero (X.act h g)
  smul_one g := map_one (X.act h g)
  smul_add g := map_add (X.act h g)
  smul_mul g := map_mul (X.act h g)

end Action
end InRing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

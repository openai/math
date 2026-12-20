module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineBC
import OAI.LinearAlgebra.TensorProduct.Induction
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Families of modules under scalar change

A web over `A` has a module for each base change, with transition maps
from the root (identity base change). This light organization will
facilitate speaking of universal exactness of sequences of cohomology
groups, without having to repeat arguments over the base and its fibers.

Good webs are universal finite projective modules.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG
open Function

namespace IsBC
variable {A B : Type*} [CommRing A] [CommRing B]
variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
variable {φ : A →+* B} {f : M →ₛₗ[φ] N}

lemma finite_target (h : IsBC f) [Module.Finite A M] : Module.Finite B N :=
  let := φ.toAlgebra
  Module.Finite.equiv h.equiv

lemma projective_target (h : IsBC f) [Module.Projective A M] : Module.Projective B N :=
  let := φ.toAlgebra
  Module.Projective.of_equiv h.equiv

lemma subsingleton_target (h : IsBC f) (hM : Subsingleton M) : Subsingleton N :=
  let := φ.toAlgebra
  h.equiv.surjective.subsingleton

lemma trivial_bc (hM : Subsingleton M) (hN : Subsingleton N) : IsBC f := by
  let := φ.toAlgebra
  exact iff_linearize.mpr ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

end IsBC

/-- Web of modules in `Type 1`. -/
structure Web (A : Type) [CommRing A] where
  fiber : ∀ {B : Type} [CommRing B], (A →+* B) → Type 1
  [add : ∀ {B : Type} [CommRing B] (φ : A →+* B), AddCommGroup (fiber φ)]
  [mod : ∀ {B : Type} [CommRing B] (φ : A →+* B), Module B (fiber φ)]
  send : ∀ {B : Type} [CommRing B] (φ : A →+* B), fiber (.id A) →ₛₗ[φ] fiber φ
  send_id (x) : send (.id A) x = x

attribute [instance] Web.add Web.mod

namespace Web

variable {A B : Type} [CommRing A] [CommRing B]

variable (U V : Web A)

abbrev root := U.fiber (.id A)

structure Good : Prop where
  finite : Module.Finite A U.root
  projective : Module.Projective A U.root
  bc {B : Type} [CommRing B] (φ : A →+* B) : IsBC (U.send φ)

def ZeroAll : Prop := ∀ {B : Type} [CommRing B] (φ : A →+* B), Subsingleton (U.fiber φ)

structure Hom where
  app : ∀ {B : Type} [CommRing B] (φ : A →+* B), U.fiber φ →ₗ[B] V.fiber φ
  comm {B : Type} [CommRing B] (φ : A →+* B) (x) : app φ (U.send φ x) = V.send φ (app (.id A) x)

instance : Zero (Hom U V) := ⟨⟨fun _ => 0, fun _ _ => (map_zero _).symm⟩⟩

variable {U V} {W : Web A}

abbrev Hom.root (f : Hom U V) : U.root →ₗ[A] V.root := f.app (.id A)

def Hom.comp (g : Hom V W) (f : Hom U V) : Hom U W where
  app φ := (g.app φ).comp (f.app φ)
  comm φ x := by rw [LinearMap.comp_apply, f.comm, g.comm]; rfl

lemma Good.zeroAll (h : U.Good) (hU : Subsingleton U.root) : U.ZeroAll :=
  fun φ => (h.bc φ).subsingleton_target hU

lemma ZeroAll.good (h : U.ZeroAll) : U.Good :=
  have := h (.id A)
  ⟨inferInstance, inferInstance, fun φ => IsBC.trivial_bc this (h φ)⟩

lemma Good.transfer (h : U.Good) (f : Hom U V)
    (hf : ∀ {B : Type} [CommRing B] (φ : A →+* B), Bijective (f.app φ)) : V.Good :=
  have := h.finite
  have := h.projective
  let e := LinearEquiv.ofBijective _ (hf (.id A))
  ⟨Module.Finite.equiv e, Module.Projective.of_equiv e,
    fun φ => (h.bc φ).square _ _ (f.comm φ) (hf _) (hf φ)⟩

lemma Good.retract (h : U.Good) (i : Hom V U) (r : Hom U V)
    (k : ∀ {B : Type} [CommRing B] (φ : A →+* B), LeftInverse (r.app φ) (i.app φ)) : V.Good :=
  have := h.finite
  have := h.projective
  ⟨Module.Finite.of_surjective r.root (k _).surjective,
    Module.Projective.of_split i.root r.root (LinearMap.ext (k _)),
    fun φ => (h.bc φ).retract _ _ _ _ (k _) (k _) (i.comm φ) (r.comm φ)⟩

lemma Good.extend (h : U.Good) (f : U.root →ₗ[A] V.root) :
    ∃ g : Hom U V, g.root = f := by
  let g {B} [CommRing B] (φ : A →+* B) := (h.bc φ).lift ((V.send φ).comp f)
  have c {B} [CommRing B] (φ : A →+* B) (x) : g φ (U.send φ x) = V.send φ (f x) :=
    (h.bc φ).lift_apply _ _
  have e : g (.id A) = f := LinearMap.ext fun x => by simpa only [send_id] using c (.id A) x
  exact ⟨⟨g, fun φ x => by rw [c, e]⟩,e⟩

lemma Good.extend_eq (h : U.Good) {f g : Hom U V} (e : f.root = g.root) (φ : A →+* B) :
    f.app φ = g.app φ :=
  (h.bc φ).ext fun x => by rw [f.comm, g.comm, show f.app _ = _ from e]

def Hom.inverse (f : Hom U V)
    (hf : ∀ {B} [CommRing B] (φ : A →+* B), Bijective (f.app φ)) : Hom V U where
  app φ := (LinearEquiv.ofBijective _ (hf φ)).symm.toLinearMap
  comm φ x := by
    apply (hf φ).1
    rw [f.comm]
    exact ((LinearEquiv.ofBijective _ (hf φ)).apply_symm_apply _).trans
      (congrArg (V.send φ) ((LinearEquiv.ofBijective _ (hf _)).apply_symm_apply _).symm)

lemma good_iff (f : Hom U V)
    (hf : ∀ {B} [CommRing B] (φ : A →+* B), Bijective (f.app φ)) :
    U.Good ↔ V.Good :=
  ⟨fun h => h.transfer f hf, fun h => h.transfer (f.inverse hf)
    (fun φ => (LinearEquiv.ofBijective _ (hf φ)).symm.bijective)⟩

variable {ι : Type}

def pi (F : ι → Web A) : Web A where
  fiber φ := ∀ i, (F i).fiber φ
  send φ := IsBC.piMap (fun i => (F i).send φ)
  send_id x := funext fun i => (F i).send_id (x i)

lemma good_pi [Finite ι] {F : ι → Web A} (h : ∀ i, (F i).Good) : (pi F).Good := by
  cases nonempty_fintype ι
  have := fun i => (h i).finite
  have := fun i => (h i).projective
  exact ⟨inferInstanceAs (Module.Finite A (∀ i, (F i).root)),
    Module.Projective.of_equiv (DirectSum.linearEquivFunOnFintype A _ (fun i => (F i).root)),
    fun φ => IsBC.pi fun i => (h i).bc φ⟩

def toPi {F : ι → Web A} (f : ∀ i, Hom U (F i)) : Hom U (pi F) where
  app φ := LinearMap.pi fun i => (f i).app φ
  comm φ x := funext fun i => (f i).comm φ x

def fromPi [Fintype ι] {F : ι → Web A} (f : ∀ i, Hom (F i) U) : Hom (pi F) U where
  app φ :=
    { toFun := fun x => ∑ i, (f i).app φ (x i)
      map_add' := by
        intro x y
        change (∑ i, (f i).app φ (x i + y i)) = _
        simp only [map_add,Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        change (∑ i, (f i).app φ (r • x i)) = r • _
        simp only [map_smul,Finset.smul_sum] }
  comm φ x := by
    change (∑ i, (f i).app φ ((F i).send φ (x i))) = U.send φ (∑ i, _)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (f i).comm φ (x i)

end Web

open TensorProduct
namespace IsBC

variable {A B : Type*} [CommRing A] [CommRing B]
variable {M N P Q : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
variable {φ : A →+* B}

/-- Tensor two semilinear maps. -/
def tensorSL (f : M →ₛₗ[φ] P) (g : N →ₛₗ[φ] Q) : M ⊗[A] N →ₛₗ[φ] P ⊗[B] Q :=
  let := φ.toAlgebra
  (map (linearize f) (linearize g)).comp
    ((AlgebraTensorModule.distribBaseChange A B M N).toLinearMap.comp (tensor A B _))

lemma tensorSL_tmul (f : M →ₛₗ[φ] P) (g : N →ₛₗ[φ] Q) (x : M) (y : N) :
    tensorSL f g (x ⊗ₜ y) = f x ⊗ₜ g y := by
  let := φ.toAlgebra
  simp only [tensorSL, LinearMap.comp_apply, tensor_apply, LinearEquiv.coe_coe,
    AlgebraTensorModule.distribBaseChange_tmul, map_tmul, linearize_tmul, one_smul]

lemma tensorSL_bc {f : M →ₛₗ[φ] P} {g : N →ₛₗ[φ] Q} (hf : IsBC f) (hg : IsBC g) :
    IsBC (tensorSL f g) := by
  let := φ.toAlgebra
  exact of_equiv ((AlgebraTensorModule.distribBaseChange A B M N).trans
    (TensorProduct.congr hf.equiv hg.equiv)) (fun _ => rfl)

end IsBC

namespace Web

variable {A : Type} [CommRing A]

def tensor (U V : Web A) : Web A where
  fiber {B} _ φ := U.fiber φ ⊗[B] V.fiber φ
  send φ := IsBC.tensorSL (U.send φ) (V.send φ)
  send_id x := by
    induction x using TensorProduct.inductionWithZero with
    | zero => exact map_zero _
    | add _ _ h k => rw [map_add,h,k]
    | tmul => rw [IsBC.tensorSL_tmul,U.send_id,V.send_id]

lemma Good.tensor {U V : Web A} (h : U.Good) (k : V.Good) : (U.tensor V).Good :=
  have := h.finite
  have := h.projective
  have := k.finite
  have := k.projective
  ⟨inferInstanceAs (Module.Finite A (U.root ⊗[A] V.root)),
    inferInstanceAs (Module.Projective A (U.root ⊗[A] V.root)),
    fun φ => (h.bc φ).tensorSL_bc (k.bc φ)⟩

end Web
end OAI.NumberTheory.BSD.RADCOM.AG

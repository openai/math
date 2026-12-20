module
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import OAI.LinearAlgebra.TensorProduct.Induction

/-! # Scalar extension property of semilinear maps -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG
open Function TensorProduct

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {M N P : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [AddCommGroup P] [Module C P]
variable {φ : A →+* B} {ψ : B →+* C} {χ : A →+* C}

/-- A semilinear map exhibits scalar extension. -/
structure IsBC (f : M →ₛₗ[φ] N) : Prop where
  model : ∀ [Algebra A B], algebraMap A B = φ →
    ∃ e : B ⊗[A] M ≃ₗ[B] N, ∀ x, e (1 ⊗ₜ x) = f x

namespace IsBC

section
variable [Algebra A B]

/-- Canonical semilinear map into a tensor product. -/
def tensor (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    M →ₛₗ[algebraMap A B] B ⊗[A] M where
  toFun x := 1 ⊗ₜ x
  map_add' _ _ := tmul_add ..
  map_smul' _ _ := by rw [tmul_smul, algebraMap_smul]

@[simp] lemma tensor_apply (x : M) : tensor A B M x = 1 ⊗ₜ x := rfl

lemma linearize_exists (f : M →ₛₗ[algebraMap A B] N) :
    ∃ g : B ⊗[A] M →ₗ[B] N, ∀ b x, g (b ⊗ₜ x) = b • f x := by
  let := Module.compHom N (algebraMap A B)
  let : IsScalarTower A B N :=
    ⟨fun a b n => (congrArg (· • n) (Algebra.smul_def a b)).trans (mul_smul _ _ _)⟩
  let l : M →ₗ[A] N := { f with map_smul' := f.map_smul' }
  exact ⟨AlgebraTensorModule.lift (LinearMap.toSpanSingleton B _ l),
    fun _ _ => AlgebraTensorModule.lift_tmul ..⟩

/-- Linearization of a semilinear map. -/
def linearize (f : M →ₛₗ[algebraMap A B] N) : B ⊗[A] M →ₗ[B] N :=
  (linearize_exists f).choose

@[simp] lemma linearize_tmul (f : M →ₛₗ[algebraMap A B] N) (b : B) (x : M) :
    linearize f (b ⊗ₜ x) = b • f x :=
  (linearize_exists f).choose_spec _ _

variable {f : M →ₛₗ[algebraMap A B] N}

lemma of_equiv (e : B ⊗[A] M ≃ₗ[B] N)
    (h : ∀ x, e (1 ⊗ₜ x) = f x) : IsBC f := by
  rename_i alg
  constructor
  intro alg' hh
  obtain rfl : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun hh)
  exact ⟨e,h⟩

lemma tensor_isBC : IsBC (tensor A B M) :=
  of_equiv (LinearEquiv.refl _ _) (fun _ => rfl)

lemma iff_linearize : IsBC f ↔ Bijective (linearize f) := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := h.model rfl
    have : linearize f = e.toLinearMap := by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.inductionWithZero with
      | zero => simp
      | add _ _ hx hy => rw [map_add,map_add,hx,hy]
      | tmul b x =>
        rw [linearize_tmul, ← he, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
        rfl
    exact this ▸ e.bijective
  · intro h
    apply of_equiv (LinearEquiv.ofBijective _ h)
    intro x
    exact (linearize_tmul _ _ _).trans (one_smul _ _)

/-- Base change equivalence. -/
def equiv (h : IsBC f) : B ⊗[A] M ≃ₗ[B] N :=
  LinearEquiv.ofBijective _ (iff_linearize.mp h)

@[simp] lemma equiv_tmul (h : IsBC f) (b : B) (x : M) :
    h.equiv (b ⊗ₜ x) = b • f x := linearize_tmul ..

end
variable {f : M →ₛₗ[φ] N}

/-- Induction on the scalar extension. -/
@[elab_as_elim] lemma induction (h : IsBC f) {P : N → Prop} (y : N)
    (gen : ∀ b : B, ∀ x, P (b • f x))
    (add : ∀ u v, P u → P v → P (u + v)) : P y := by
  let := φ.toAlgebra
  obtain ⟨x,rfl⟩ := h.equiv.surjective y
  induction x using TensorProduct.inductionWithZero with
  | zero => simpa using gen 0 0
  | tmul => rw [equiv_tmul]; apply gen
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

lemma ext (h : IsBC f) {g k : N →ₛₗ[ψ] P} (he : ∀ x, g (f x) = k (f x)) : g = k :=
  LinearMap.ext fun y => h.induction y
    (fun _ _ => by rw [map_smulₛₗ, map_smulₛₗ, he])
    (fun _ _ e e' => by rw [map_add,map_add,e,e'])

section
variable {Q : Type*} [AddCommGroup Q] [Module B Q]

/-- Lift a map out of the source. -/
def lift (h : IsBC f) (g : M →ₛₗ[φ] Q) : N →ₗ[B] Q :=
  let := φ.toAlgebra
  (linearize g).comp h.equiv.symm.toLinearMap

@[simp] lemma lift_apply (h : IsBC f) (g : M →ₛₗ[φ] Q) (x : M) :
    h.lift g (f x) = g x := by
  let := φ.toAlgebra
  change linearize g (h.equiv.symm (f x)) = g x
  rw [show f x = h.equiv (1 ⊗ₜ x) by simp, LinearEquiv.symm_apply_apply,
    linearize_tmul, one_smul]

/-- Comparison criterion for two targets under the same source. -/
lemma iff_bijective (h : IsBC f) {g : M →ₛₗ[φ] Q} (k : N →ₗ[B] Q)
    (he : ∀ x, k (f x) = g x) : IsBC g ↔ Bijective k := by
  let := φ.toAlgebra
  have : linearize g = k.comp h.equiv.toLinearMap := by
    apply tensor_isBC.ext
    intro x
    simp [he]
  rw [iff_linearize, this]
  exact h.equiv.bijective.of_comp_iff _
end

section

lemma exists_lift (h : IsBC f) (ψ : B →+* C) (hψ : ψ.comp φ = χ)
    (g : M →ₛₗ[χ] P) :
    ∃ k : N →ₛₗ[ψ] P, ∀ x, k (f x) = g x := by
  subst χ
  let := Module.compHom P ψ
  let g' : M →ₛₗ[φ] P := { g with map_smul' := g.map_smul' }
  exact ⟨{ h.lift g' with map_smul' := (h.lift g').map_smul' }, h.lift_apply g'⟩

variable [RingHomCompTriple φ ψ χ]

lemma comp {g : N →ₛₗ[ψ] P} (hg : IsBC g) (h : IsBC f) :
    IsBC (g.comp f : M →ₛₗ[χ] P) := by
  let := χ.toAlgebra
  let t : M →ₛₗ[χ] C ⊗[A] M := tensor A C M
  obtain ⟨k,hk⟩ := h.exists_lift ψ RingHomCompTriple.comp_eq t
  let l := linearize (g.comp f : M →ₛₗ[χ] P)
  have hl (x) : l (t x) = g (f x) :=
    (linearize_tmul _ _ _).trans (one_smul _ _)
  have e₁ : l.comp (hg.lift k) = LinearMap.id := by
    apply hg.ext
    have e : l.comp k = g := h.ext (fun x => by rw [LinearMap.comp_apply,hk,hl])
    intro y
    rw [LinearMap.comp_apply,lift_apply]
    exact DFunLike.congr_fun e y

  have e₂ : (hg.lift k).comp l = LinearMap.id := by
    have ht : IsBC t := tensor_isBC
    apply ht.ext
    intro x
    rw [LinearMap.comp_apply,hl,lift_apply,hk,LinearMap.id_apply]
  apply iff_linearize.mpr
  change Bijective l
  exact ⟨(show LeftInverse (hg.lift k) l from DFunLike.congr_fun e₂).injective,
    (show RightInverse (hg.lift k) l from DFunLike.congr_fun e₁).surjective⟩

lemma comp_iff (g : N →ₛₗ[ψ] P) (h : IsBC f) :
    IsBC (g.comp f : M →ₛₗ[χ] P) ↔ IsBC g := by
  refine ⟨fun hgf => ?_, fun hg => hg.comp h⟩
  let := ψ.toAlgebra
  let k : N →ₛₗ[ψ] C ⊗[B] N := tensor B C N
  have hk : IsBC k := tensor_isBC
  apply iff_linearize.mpr
  exact ((hk.comp h).iff_bijective (linearize g)
    (fun x => (linearize_tmul _ _ _).trans (one_smul _ _))).mp hgf

end

lemma comp_iff_of_eq (h : IsBC f) (e : ψ.comp φ = χ)
    {g : N →ₛₗ[ψ] P} {k : M →ₛₗ[χ] P} (he : ∀ x, g (f x) = k x) :
    IsBC k ↔ IsBC g := by
  let : RingHomCompTriple φ ψ χ := ⟨e⟩
  rw [← show g.comp f = k from LinearMap.ext he]
  exact h.comp_iff g

lemma comp_of_eq (h : IsBC f) {g : N →ₛₗ[ψ] P} (hg : IsBC g) (e : ψ.comp φ = χ)
    {k : M →ₛₗ[χ] P} (he : ∀ x, g (f x) = k x) : IsBC k :=
  (h.comp_iff_of_eq e he).mpr hg

lemma id : IsBC (LinearMap.id : M →ₗ[A] M) :=
  of_equiv (TensorProduct.lid A M) (fun _ => one_smul _ _)

lemma linear_iff {Q : Type*} [AddCommGroup Q] [Module A Q] (l : M →ₗ[A] Q) :
    IsBC l ↔ Bijective l := id.iff_bijective l (fun _ => rfl)

lemma square {M' N' : Type*} [AddCommGroup M'] [Module A M']
    [AddCommGroup N'] [Module B N'] (h : IsBC f) {f' : M' →ₛₗ[φ] N'}
    (g : M →ₗ[A] M') (k : N →ₗ[B] N') (he : ∀ x, k (f x) = f' (g x))
    (hg : Bijective g) (hk : Bijective k) : IsBC f' :=
  (((linear_iff g).mpr hg).comp_iff f').mp ((h.iff_bijective k he).mpr hk)

end IsBC
end OAI.NumberTheory.BSD.RADCOM.AG

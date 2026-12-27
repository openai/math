module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Tape
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Workspaces

At one stage and frequency we do computations over an ink algebra `R`,
with tape cell `I → (R ⊗ 𝓞 K)`. This file provides general lemmas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open NumberField
open scoped TensorProduct

namespace BSD.H.Model

variable (R : Type) [CommRing R]
variable (K : Type) [Field K]
variable (I : Type)

abbrev Work := I → R ⊗[ℤ] 𝓞 K

namespace Work

def enter : (I → 𝓞 K) →+ Work R K I where
  toFun x i := (1:R) ⊗ₜ[ℤ] x i
  map_add' _ _ := funext fun _ => TensorProduct.tmul_add ..
  map_zero' := funext fun _ => TensorProduct.tmul_zero ..

lemma enter_apply (x i) : enter R K I x i = (1:R) ⊗ₜ[ℤ] x i := rfl

variable [Finite I]

def basis : (R ⊗[ℤ] (I → 𝓞 K)) ≃ₗ[R] Work R K I := by
  classical
  letI := Fintype.ofFinite I
  exact TensorProduct.piRight ℤ R R _

lemma basis_one (x) : basis R K I (1 ⊗ₜ x) = enter R K I x := rfl

variable {K I}

@[simp] lemma basis_symm_enter (x) :
    (basis R K I).symm (enter R K I x) = 1 ⊗ₜ x := by rw [← basis_one]; exact LinearEquiv.symm_apply_apply ..

@[elab_as_elim]
lemma induction {P : Work R K I → Prop}
    (start : ∀ x, P (enter R K I x))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a:R) x, P x → P (a • x))
    (x) : P x := by
  obtain ⟨x,rfl⟩ := (basis R K I).surjective x
  induction x with
  | add x y h g => rw [map_add]; exact add _ _ h g
  | tmul a x =>
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, basis_one]
    exact smul _ _ (start x)

variable {L J : Type} [Field L] [Finite J]
variable (f : (I → 𝓞 K) →+ (J → 𝓞 L))

/-- Extension of additive grid maps over R. -/
def act : Work R K I →ₗ[R] Work R L J :=
  (basis R L J).toLinearMap ∘ₗ f.toIntLinearMap.baseChange R ∘ₗ (basis R K I).symm.toLinearMap

@[simp] lemma act_enter (x) :
    act R f (enter R K I x) = enter R L J (f x) := by
  simp [act,basis_one]

lemma act_id (x : Work R K I) : act R (.id _) x = x := by
  induction x using induction with
  | start => exact act_enter ..
  | add _ _ h g => rw [map_add,h,g]
  | smul _ _ h => rw [map_smul,h]

lemma act_nat (n : ℕ) (x : Work R K I) : act R (n • AddMonoidHom.id _) x = n • x := by
  induction x using induction with
  | start => rw [act_enter]; exact map_nsmul (enter ..) n _
  | add _ _ h g => rw [map_add,h,g,smul_add]
  | smul _ _ h => rw [map_smul,h,smul_comm]

variable {M T : Type} [Field M] [Finite T]

lemma act_comp (g : (J → 𝓞 L) →+ (T → 𝓞 M)) (x) :
    act R (g.comp f) x = act R g (act R f x) := by
  induction x using induction with
  | start => simp
  | add _ _ h g => simp only [map_add,h,g]
  | smul _ _ h => simp only [map_smul,h]

section
open Algebra.TensorProduct
variable (J)
variable (I : Type) [Fintype I]

lemma act_matrix (F : Matrix J I (𝓞 K)) (x) :
    act R (F.mulVecLin.toAddMonoidHom) x = (F.map includeRight).mulVec x := by
  induction x using induction with
  | start x =>
    rw [act_enter]
    ext1 j
    change includeRight (F.mulVec x j) = _
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]
    rfl
  | add _ _ h g => rw [map_add,h,g,Matrix.mulVec_add]
  | smul _ _ h => rw [map_smul,h,Matrix.mulVec_smul]

end

section
variable {S : Type} [CommRing S] (σ : S →+* 𝓞 K) (τ : S →+* 𝓞 L)
open Algebra.TensorProduct

abbrev relay : R ⊗[ℤ] S →ₐ[R] R ⊗[ℤ] 𝓞 K :=
  map (AlgHom.id _ R) σ.toIntAlgHom

omit [Finite I] in
lemma enter_smul (a : R) (s : 𝓞 K) (x : I → 𝓞 K) :
    (a ⊗ₜ[ℤ] s) • enter R K I x = a • enter R K I (s • x) := by
  ext1 i
  rw [Pi.smul_apply,Pi.smul_apply,enter_apply,enter_apply,Pi.smul_apply,
    smul_eq_mul, tmul_mul_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  rfl

lemma act_relay (hf : ∀ s x, f (σ s • x) = τ s • f x) (w : R ⊗[ℤ] S) (x) :
    act R f (relay R σ w • x) = relay R τ w • act R f x := by
  induction x using induction with
  | add _ _ h g => rw [smul_add,map_add,h,g,map_add,smul_add]
  | smul a _ h => rw [←smul_comm a,map_smul,h,map_smul,smul_comm a]
  | start x =>
    rw [act_enter]
    induction w with
    | add _ _ h g => rw [map_add,add_smul,map_add,h,g,map_add,add_smul]
    | tmul a s =>
      change act R f ((a ⊗ₜ σ s) • _) = (a ⊗ₜ τ s) • _
      rw [enter_smul,enter_smul,map_smul,act_enter,hf]

end

variable [NumberField K] [NumberField L]
variable (K I)

/-- The projection from the workspace to the digit module. -/
def encode (m : ℕ) : Work R K I →ₗ[R] R ⊗[ℤ] Letters K I m :=
  (record K I m).toIntLinearMap.baseChange R ∘ₗ (basis R K I).symm.toLinearMap

@[simp] lemma encode_enter (m x) :
    encode R K I m (enter R K I x) = 1 ⊗ₜ record K I m x := by simp [encode]

lemma encode_surj (m : ℕ) [NeZero m] : Function.Surjective (encode R K I m) :=
  (LinearMap.baseChange_surjective (g := (record K I m).toIntLinearMap) R
    (record_surj K I m)).comp (basis R K I).symm.surjective

variable {K I}

lemma encode_act {m m' : ℕ} [NeZero m] (h : m' ∣ m) (x) :
    encode R L J m' (act R f x) =
      (modMap h f).toIntLinearMap.baseChange R (encode R K I m x) := by
  induction x using induction with
  | start => simp
  | add _ _ h g => simp only [map_add,h,g]
  | smul _ _ h => simp only [map_smul,h]

end BSD.H.Model.Work

end OAI.NumberTheory.BirchSwinnertonDyer

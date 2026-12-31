module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Kit
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Orthogonal projection via trace pairing. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open scoped Matrix ComplexConjugate

section Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma trace_pos (f : Matrix ι κ ℂ) (h : (f * (f.map conj)ᵀ).trace = 0) : f = 0 := by
  have e : (∑ i, ∑ j, Complex.normSq (f i j)) = 0 := by
    apply Complex.ofReal_injective
    change Complex.ofRealHom _ = Complex.ofRealHom _
    simpa [Matrix.trace, Matrix.mul_apply, Complex.mul_conj] using h
  ext i j
  apply Complex.normSq_eq_zero.mp
  replace e := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp e i
    (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _)).mp e j (Finset.mem_univ _)

private def tracePair : Matrix ι κ ℂ →ₗ[ℂ] Module.Dual ℂ (Matrix κ ι ℂ) where
  toFun f :=
    { toFun := fun g => (f * g).trace
      map_add' := by intros; simp [Matrix.mul_add]
      map_smul' := by intros; simp }
  map_add' f g := by ext; simp [Matrix.add_mul]
  map_smul' c f := by ext; simp

variable (U : Submodule ℂ (Matrix ι κ ℂ)) (V : Submodule ℂ (Matrix κ ι ℂ))

private def pairing : U →ₗ[ℂ] Module.Dual ℂ V :=
  V.dualRestrict ∘ₗ tracePair ∘ₗ U.subtype

private lemma pairing_injective (h : ∀ f ∈ U, (f.map conj)ᵀ ∈ V) :
    Function.Injective (pairing U V) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  exact trace_pos _ (LinearMap.congr_fun hf ⟨_, h _ f.property⟩)

private lemma pairing_bijective (h : ∀ f ∈ U, (f.map conj)ᵀ ∈ V)
    (k : ∀ g ∈ V, (g.map conj)ᵀ ∈ U) : Function.Bijective (pairing U V) := by
  have a := pairing_injective U V h
  refine ⟨a, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp a⟩
  have e := LinearMap.finrank_le_finrank_of_injective (pairing_injective V U k)
  rw [Subspace.dual_finrank_eq] at e
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective a)
    ((Subspace.dual_finrank_eq ..).le.trans e)

public lemma exists_trace (ℓ : Matrix κ ι ℂ →ₗ[ℂ] ℂ) :
    ∃ f : Matrix ι κ ℂ, ∀ g, ℓ g = (f * g).trace := by
  let U : Submodule ℂ (Matrix ι κ ℂ) := ⊤
  let V : Submodule ℂ (Matrix κ ι ℂ) := ⊤
  obtain ⟨f, hf⟩ :=
    (pairing_bijective U V (fun _ _ => trivial) (fun _ _ => trivial)).2 (V.dualRestrict ℓ)
  exact ⟨f, fun g => LinearMap.congr_fun hf.symm ⟨g, trivial⟩⟩

public lemma eq_of_trace (f g : Matrix ι κ ℂ)
    (h : ∀ x, (f * x).trace = (g * x).trace) : f = g := by
  apply sub_eq_zero.mp
  apply trace_pos
  rw [Matrix.sub_mul, Matrix.trace_sub, h, sub_self]

end Matrix

namespace TensorKit

variable {n : ℕ} {E : Type} [NeZero n]
variable {F : Family n E} (K : TensorKit F) {A B C : Word n E}

private def pairIso (K : TensorKit F) (A B) : F A B ≃ₗ[ℂ] Module.Dual ℂ (F B A) :=
  LinearEquiv.ofBijective _ (pairing_bijective _ _
    (fun _ h => K.transpose (K.conjugate h))
    (fun _ h => K.transpose (K.conjugate h)))

private def project (K : TensorKit F) (A B) : Mat A B ℂ →ₗ[ℂ] F A B :=
  (K.pairIso A B).symm.toLinearMap ∘ₗ (F B A).dualRestrict ∘ₗ tracePair

/-- Orthogonal projection onto the family. -/
public def proj (K : TensorKit F) : Mat A B ℂ →ₗ[ℂ] Mat A B ℂ :=
  (F A B).subtype ∘ₗ K.project A B

public lemma proj_mem (f : Mat A B ℂ) : K.proj f ∈ F A B := (K.project A B f).property

public lemma trace_proj (f : Mat A B ℂ) {g} (hg : g ∈ F B A) :
    (K.proj f * g).trace = (f * g).trace :=
  LinearMap.congr_fun
    ((K.pairIso A B).apply_symm_apply ((F B A).dualRestrict (tracePair f))) ⟨_, hg⟩

public lemma proj_eq (f : Mat A B ℂ) {g} (hg : g ∈ F A B)
    (h : ∀ x ∈ F B A, (f * x).trace = (g * x).trace) : K.proj f = g := by
  apply congrArg Subtype.val (a₁ := K.project A B f) (a₂ := ⟨_, hg⟩)
  apply (K.pairIso A B).injective
  exact LinearMap.ext (fun x => (K.trace_proj f x.property).trans (h _ x.property))

public lemma proj_of_mem {f} (hf : f ∈ F A B) : K.proj f = f :=
  K.proj_eq f hf (fun _ _ => rfl)

public lemma proj_mul_left {f} (hf : f ∈ F B C) (g : Mat A B ℂ) :
    K.proj (f * g) = f * K.proj g := by
  refine K.proj_eq _ (K.mul hf (K.proj_mem _)) ?_
  intro x hx
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc g]
  symm
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  exact K.trace_proj g (K.mul hx hf)

public lemma proj_mul_right (f : Mat B C ℂ) {g} (hg : g ∈ F A B) :
    K.proj (f * g) = K.proj f * g := by
  refine K.proj_eq _ (K.mul (K.proj_mem _) hg) ?_
  intro x hx
  rw [Matrix.mul_assoc, Matrix.mul_assoc, K.trace_proj f (K.mul hg hx)]

end TensorKit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

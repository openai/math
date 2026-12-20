module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Spec
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Tensor products of corners
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}


/-- External product of the corners. -/
abbrev U (k C : Type) [Field k] [CommRing C] [Algebra k C] (q : ℕ) (ι : Type) :=
  ⨂[k] _ : Pos q, ι → C

variable (k) in
/-- Pure tensor of corners. -/
def word : MultilinearMap k (fun _ : Pos q => ι → C) (U k C q ι) :=
  PiTensorProduct.tprod k

variable {κ N : Type} [AddCommGroup N] [Module k N]

lemma word_ext {f g : U k C q ι →ₗ[k] N}
    (h : ∀ v, f (word k v) = g (word k v)) : f = g :=
  PiTensorProduct.ext (MultilinearMap.ext h)

lemma finrank_U [Fintype ι] [FiniteDimensional k C] :
    finrank k (U k C q ι) = (Fintype.card ι * finrank k C)^(q+1) := by
  rw [finrank_eq_card_basis
    (Basis.piTensorProduct (fun _ : Pos q => finBasis k (ι → C)))]
  simp [Pos, finrank_pi_fintype]

/-- Scaling the slots. -/
def scale (a : Pos q → C) : U k C q ι →ₗ[k] U k C q ι :=
  PiTensorProduct.map fun i => a i • LinearMap.id

lemma scale_word (a : Pos q → C) (v : Pos q → ι → C) :
    scale a (word k v) = word k (fun i => a i • v i) :=
  PiTensorProduct.map_tprod _ _

lemma scale_comm (a b : Pos q → C) (x : U k C q ι) :
    scale a (scale b x) = scale b (scale a x) := by
  suffices (scale a).comp (scale b) = ((scale b).comp (scale a) :
      U k C q ι →ₗ[k] _) from LinearMap.congr_fun this x
  apply word_ext; intro v
  simp only [LinearMap.comp_apply, scale_word]
  exact congrArg _ (funext fun i => smul_comm _ _ _)

/-- External product subspace. -/
def box (P : Pos q → Submodule k (ι → C)) : Submodule k (U k C q ι) :=
  Submodule.span k {x | ∃ v, (∀ i, v i ∈ P i) ∧ word k v = x}

variable {P Q : Pos q → Submodule k (ι → C)} {R : Submodule k (U k C q ι)}
variable {v : Pos q → ι → C}

lemma box_mem (hv : ∀ i, v i ∈ P i) : word k v ∈ box P :=
  Submodule.subset_span ⟨v, hv, rfl⟩

lemma box_le (h : ∀ v, (∀ i, v i ∈ P i) → word k v ∈ R) : box P ≤ R :=
  Submodule.span_le.mpr (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)

lemma box_send (f : U k C q ι →ₗ[k] N) {B : Submodule k N} {x} (hx : x ∈ box P)
    (h : ∀ v, (∀ i, v i ∈ P i) → f (word k v) ∈ B) :
    f x ∈ B :=
  box_le (R := B.comap f) h hx

lemma box_mono (h : ∀ i, P i ≤ Q i) : box P ≤ box Q :=
  box_le (fun _ hv => box_mem (fun i => h i (hv i)))

lemma scale_mem_box (a : Pos q → C) {x} (hx : x ∈ box P)
    (h : ∀ i, ∀ x ∈ P i, a i • x ∈ Q i) :
    scale a x ∈ box Q := by
  apply box_send _ hx
  intro v hv
  rw [scale_word]
  exact box_mem (fun i => h i _ (hv i))

/-- Strip: only one slot constrained. -/
def strip (i : Pos q) (H : Submodule k (ι → C)) :=
  box (fun j => if j = i then H else ⊤)

lemma le_strip (i : Pos q) : box P ≤ strip i (P i) :=
  box_mono (fun j => by by_cases h : j = i <;> simp [h])

lemma scale_mem_strip {a : Pos q → C} {i : Pos q} (h : a i = 1)
    {H : Submodule k (ι → C)} {x} (hx : x ∈ strip i H) :
    scale a x ∈ strip i H := by
  apply scale_mem_box _ hx
  intro j y
  by_cases e : j = i <;> simp [e, h]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

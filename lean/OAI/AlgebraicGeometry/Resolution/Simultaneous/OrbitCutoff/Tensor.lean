module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Word
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Coefficients of motion words after scalar extension

The word `w` acts by its Taylor operator on the right factor of `K ⊗[k] A`.
Multiplying the factors gives a coefficient in `K`. Adding the cost of `w` to
the log valuation of that coefficient gives its weighted value.

A window is a list of letter slots. A slot contributes a Taylor coefficient
of any order, including zero, so a fitting word may skip slots. A window
maximum is a valuation on the tensor product attaining the supremum of the
weighted values of fitting words on each tensor.
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

open FormalMotion

noncomputable section
universe u v

variable {k K ι : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

open TensorProduct

/-- On each mark, the weighted value of every word of degree at most `D`
is bounded by the value of the mark. -/
def RespectsMarks (σ : ι → FormalMotion A) (m : LogValuation K Γ) (c : ι → Γ) (M : Set K) (D : ℕ) :
    Prop :=
  ∀ f ∈ M, ∀ w : Word ι, w.degree ≤ D → w.weightedValue σ m c f ≤ m f

lemma RespectsMarks.mono {σ : ι → FormalMotion A} {m : LogValuation K Γ} {c : ι → Γ}
    {L M : Set K} {d D : ℕ}
    (h : RespectsMarks σ m c M D) (hsub : L ⊆ M) (hle : d ≤ D) : RespectsMarks σ m c L d :=
  fun _ hf w hw => h _ (hsub hf) w (hw.trans hle)

/-- Tensor product for testing independence over the coefficient field. -/
abbrev RelativeTensor (A : Subalgebra k K) := K ⊗[k] A

/-- Multiply the two tensor factors using the inclusion `A → K`. -/
def augmentation (A : Subalgebra k K) : RelativeTensor A →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) A.val fun _ _ => .all _ _

lemma augmentation_tmul (a : K) (b : A) : augmentation A (a ⊗ₜ[k] b) = a * ↑b := by
  simp [augmentation, Algebra.TensorProduct.lift_tmul]

variable (σ : ι → FormalMotion A)

/-- Apply the Taylor operator to the right tensor factor. -/
def taylorRight (w : Word ι) : RelativeTensor A →ₗ[K] RelativeTensor A :=
  LinearMap.baseChange K ((w.taylor σ).restrict (p := A.toSubmodule) (q := A.toSubmodule)
    (fun _ hx => w.taylor_mem σ hx))

/-- The coefficient obtained by applying the word on the right and multiplying the factors. -/
def coeff (w : Word ι) : RelativeTensor A →ₗ[K] K :=
  (augmentation A).toLinearMap.comp (taylorRight σ w)

/-- Logarithmic value of the coefficient plus the cost of the word. -/
def weightedValue (m : LogValuation K Γ) (c : ι → Γ) (w : Word ι)
    (t : RelativeTensor A) : WithBot Γ :=
  m (coeff σ w t) + ↑(w.cost c)

lemma taylorRight_tmul (w : Word ι) (a : K) (b : A) :
    taylorRight σ w (a ⊗ₜ[k] b) = a ⊗ₜ[k] (⟨w.taylor σ b, w.taylor_mem σ b.property⟩ : A) := by
  simp only [taylorRight, LinearMap.baseChange_tmul]
  rfl

lemma taylorRight_tmul_single (i : ι) (j : ℕ) (a : K) (b : A) :
    taylorRight σ (.single i j) (a ⊗ₜ[k] b) =
      a ⊗ₜ[k] (⟨(σ i).taylor j b, (σ i).taylor_mem j b.property⟩ : A) := by
  simp [taylorRight_tmul]

lemma coeff_tmul (w : Word ι) (a : K) (b : A) :
    coeff σ w (a ⊗ₜ[k] b) = a * w.taylor σ b := by simp [coeff, taylorRight_tmul, augmentation_tmul]

lemma taylorRight_nil (t : RelativeTensor A) : taylorRight σ .nil t = t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [taylorRight_tmul]
  | add _ _ hx hy => rw [map_add, hx, hy]

lemma taylorRight_append (v w : Word ι) (t : RelativeTensor A) :
    taylorRight σ (v ++ w) t = taylorRight σ v (taylorRight σ w t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => simp [taylorRight_tmul]
  | add _ _ hx hy => simp [hx, hy]

lemma coeff_nil (t : RelativeTensor A) : coeff σ .nil t = augmentation A t := by
  simp [coeff, taylorRight_nil]

lemma coeff_append (v w : Word ι) (t : RelativeTensor A) :
    coeff σ (v ++ w) t = coeff σ v (taylorRight σ w t) := by
  simp only [coeff, LinearMap.comp_apply, taylorRight_append]

open Finset in
lemma taylorRight_single_mul (i : ι) (j : ℕ) (s t : RelativeTensor A) :
    taylorRight σ (.single i j) (s * t) =
      ∑ p ∈ antidiagonal j, taylorRight σ (.single i p.1) s * taylorRight σ (.single i p.2) t := by
  induction s using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [add_mul, hx, hy, sum_add_distrib]
  | tmul a b =>
    induction t using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [mul_add, hx, hy, sum_add_distrib]
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, taylorRight_tmul_single, ← tmul_sum]
      congr 1
      apply Subtype.ext
      simp [FormalMotion.taylor_mul]

variable (m : LogValuation K Γ) (c : ι → Γ)

lemma weightedValue_tmul (w : Word ι) (b : A) :
    weightedValue σ m c w ((1 : K) ⊗ₜ[k] b) = w.weightedValue σ m c b := by
  simp [weightedValue, Word.weightedValue, coeff_tmul]

lemma weightedValue_append (v w : Word ι) (t : RelativeTensor A) :
    weightedValue σ m c (v ++ w) t = weightedValue σ m c v (taylorRight σ w t) + ↑(w.cost c) := by
  simp [weightedValue, coeff_append, add_assoc]

lemma weightedValue_post (v : Word ι) (i : ι) (j : ℕ) (t : RelativeTensor A) :
    weightedValue σ m c (v.post i j) t =
      weightedValue σ m c v (taylorRight σ (.single i j) t) + ↑(j • c i) := by
  rw [Word.post, weightedValue_append, Word.cost_single]

lemma weightedValue_eq_bot_iff (w : Word ι) (t : RelativeTensor A) :
    weightedValue σ m c w t = ⊥ ↔ coeff σ w t = 0 := by
  simp [weightedValue]

/-- Words fitting a window (list in reverse reading order). The head is
the letter acting first on functions, i.e., evaluated last starting from the valuation. -/
inductive FitsWindow : List ι → Word ι → Prop
  | nil : FitsWindow [] .nil
  | post {W v} (h : FitsWindow W v) (i : ι) (j : ℕ) : FitsWindow (i :: W) (v.post i j)

lemma FitsWindow.cons {W : List ι} {w : Word ι} (h : FitsWindow W w) (i : ι) :
    FitsWindow (i :: W) w := by simpa using h.post i 0

lemma fitsWindow_nil (W : List ι) : FitsWindow W .nil := by
  induction W with
  | nil => exact .nil
  | cons i W ih => exact ih.cons i

/-- A window valuation exactly computes maxima on tensors. -/
structure IsWindowMaximum (W : List ι) (ν : LogValuation (RelativeTensor A) Γ) : Prop where
  weightedValue_le (t : RelativeTensor A) {w} : FitsWindow W w → weightedValue σ m c w t ≤ ν t
  attains (t : RelativeTensor A) : ∃ w, FitsWindow W w ∧ weightedValue σ m c w t = ν t

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

module

public import OAI.NumberTheory.Langlands.ED.Width.WidthBlock
public import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Principal blocks; completing a positive block
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Width

open Matrix
open scoped ComplexOrder

variable {d e K : Type}

section
variable [CommRing K] [StarRing K]

@[simp] lemma corner_val (W : Width d K) (f : e → d) :
    (W.corner f).val = W.val.submatrix f f := rfl

@[simp] lemma corner_zero (f : e → d) :
    (0 : Width d K).corner f = 0 := rfl

@[simp] lemma corner_add (W V : Width d K) (f : e → d) :
    (W + V).corner f = W.corner f + V.corner f := rfl

@[simp] lemma corner_sub (W V : Width d K) (f : e → d) :
    (W - V).corner f = W.corner f - V.corner f := rfl

@[simp] lemma corner_neg (W : Width d K) (f : e → d) :
    (-W).corner f = -W.corner f := rfl

@[simp] lemma corner_sq (x : d → K) (f : e → d) :
    (sq x).corner f = sq (x ∘ f) := rfl

@[simp] lemma corner_inl (W : Width d K) (V : Width e K) :
    (W.sum V).corner Sum.inl = W := rfl

@[simp] lemma corner_inr (W : Width d K) (V : Width e K) :
    (W.sum V).corner Sum.inr = V := rfl

@[simp] lemma corner_inl_offBlock (x : d → K) (y : e → K) :
    (offBlock x y).corner Sum.inl = 0 := by simp [offBlock, Function.comp_def]

@[simp] lemma corner_inr_offBlock (x : d → K) (y : e → K) :
    (offBlock x y).corner Sum.inr = 0 := by simp [offBlock, Function.comp_def]

@[simp] lemma corner_sum {ι : Type*} (s : Finset ι) (W : ι → Width d K) (f : e → d) :
    (∑ i ∈ s, W i).corner f = ∑ i ∈ s, (W i).corner f :=
  map_sum (⟨⟨(·.corner f), rfl⟩, fun _ _ => rfl⟩ : Width d K →+ Width e K) W s

end

lemma Positive.corner {W : Width d} (h : W.Positive)
    {f : e → d} (hf : Function.Injective f) :
    (W.corner f).Positive :=
  PosDef.submatrix h hf

lemma Nonneg.corner {W : Width d} (h : W.Nonneg) (f : e → d) : (W.corner f).Nonneg :=
  PosSemidef.submatrix h f

/-- A positive definite corner can be completed without changing the mixed
block. -/
lemma fill_right [Fintype d] [Fintype e] {X : Width (d ⊕ e)}
    (h : (X.corner Sum.inl).Positive) :
    ∃ V : Width e, Width.Nonneg (X + Width.sum 0 V) := by
  classical
  let W := X.corner Sum.inl
  let D := X.corner Sum.inr
  obtain ⟨q,hq,hp⟩ := (h.sum positive_one).exists_sub_smul (W.sum D - X)
  let s := Sum.elim (fun _ : d => (1 : GaussRat)) (fun _ : e => ((q⁻¹:ℚ) : GaussRat))

  have hnz : (q : GaussRat) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨(q⁻¹)^2 • 1 - D, ?_⟩
  convert hp.nonneg.pull (diagonal s) using 1
  apply ext
  rintro (i|i) (j|j) <;> simp [pull_val, s, D, W, Rat.smul_def]
  · rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
  · rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
  · rw [← inv_pow]; ring

lemma fill_left [Fintype d] [Fintype e] {X : Width (d ⊕ e)}
    (h : (X.corner Sum.inr).Positive) :
    ∃ W : Width d, Width.Nonneg (X + Width.sum W 0) := by
  have : ((X.corner Sum.swap).corner Sum.inl).Positive := h
  obtain ⟨W,hW⟩ := fill_right this
  use W
  convert hW.corner Sum.swap using 1
  apply ext
  rintro (i|i) (j|j) <;> simp

end OAI.NumberTheory.Langlands.ED.Width

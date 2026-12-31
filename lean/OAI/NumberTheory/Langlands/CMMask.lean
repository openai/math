module

public import OAI.NumberTheory.Langlands.MaximalCM
public import OAI.ArithmeticGeometry.Langlands.LabelBalanced.Balanced
public import OAI.NumberTheory.Langlands.Embedding

/-!
# Balanced labels masking an orientation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open scoped ComplexConjugate
open NumberField

variable {F A : Type} [Field F] [NumberField F] [Field A]

/-- Agreement on the maximal totally real or CM subfield. -/
def SameCM (σ τ : F →+* A) : Prop := ∀ x ∈ maximalCM F, σ x = τ x

namespace SameCM

variable {σ τ σ' : F →+* A}

lemma refl (σ : F →+* A) : SameCM σ σ := fun _ _ ↦ rfl

lemma symm (h : SameCM σ τ) : SameCM τ σ := fun _ hx ↦ (h _ hx).symm

lemma trans (h : SameCM σ τ) (h' : SameCM τ σ') : SameCM σ σ' :=
  fun _ hx ↦ (h _ hx).trans (h' _ hx)

variable {E : Type} [Field E] [NumberField E]

lemma comp (h : SameCM σ τ) (f : E →+* F) : SameCM (σ.comp f) (τ.comp f) :=
  fun _ hx ↦ h _ (map_mem_maximalCM f hx)

lemma eq_comp_cm (h : SameCM σ τ) [IsCMField E] (f : E →+* F) : σ.comp f = τ.comp f :=
  RingHom.ext fun x ↦ h.comp f x (by rw [maximalCM_top_of_CM]; trivial)

end SameCM

variable [CharZero A] [IsAlgClosed A]

lemma sameCM_embConj (σ : F →+* A) (ι ι' : A →+* ℂ) :
    SameCM (embConj F ι σ) (embConj F ι' σ) := by
  intro x hx
  obtain ⟨y, hy⟩ := hx.2
  have h (j : A →+* ℂ) : embConj F j σ x = σ y :=
    j.injective <| (map_embConj ..).trans (hy (j.comp σ)).symm
  rw [h, h]

/-- Prescribe weights on one side of a conjugation-disjoint CM orientation,
arbitrarily high elsewhere. -/
lemma exists_labelBalanced_mask
    (ι : A →+* ℂ) (T : (F →+* A) → Prop) (f : (F →+* A) → ℤ)
    (hT : ∀ σ τ, SameCM σ τ → (T σ ↔ T τ))
    (hf : ∀ σ τ, SameCM σ τ → f σ = f τ)
    (hdis : ∀ σ, T σ → ¬T (embConj F ι σ))
    (B : ℤ) :
    ∃ k : (F →+* A) → ℤ, (∃ w, LabelBalanced k w) ∧
      (∀ σ, T σ → k σ = f σ) ∧ (∀ σ, ¬T σ → B < k σ) := by
  classical
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  let M := max C (B + 1)
  have hMf (σ) : f σ ≤ M := (hC (Set.mem_range_self σ)).trans (le_max_left ..)
  have hB : B < M := (lt_add_one B).trans_le (le_max_right ..)
  let t (σ) := if T σ then M - f σ else 0
  have ht (σ) : 0 ≤ t σ := by
    unfold t
    split
    · exact sub_nonneg.mpr (hMf σ)
    · exact le_rfl
  have ht' (σ τ) (h : SameCM σ τ) : t σ = t τ := by simp only [t, hT σ τ h, hf σ τ h]
  refine ⟨fun σ ↦ M - t σ + t (embConj F ι σ), ⟨2 * M, ?_⟩, ?_, ?_⟩
  · intro j σ τ h
    have : τ = embConj F j σ :=
      RingHom.ext fun x ↦ j.injective ((h _).trans (map_embConj ..).symm)
    dsimp only
    rw [ht' _ _ (sameCM_embConj σ ι j), ht' _ _ (sameCM_embConj τ ι j), this, embConj_twice]
    ring
  · intro σ hσ
    simp [t, hσ, hdis _ hσ]
  · intro σ hσ
    have : t σ = 0 := ite_eq_right hσ
    dsimp only
    rw [this, sub_zero]
    exact hB.trans_le (le_add_of_nonneg_right (ht _))

variable {E : Type} [Field E] [NumberField E]

omit [NumberField E] in
lemma embConj_comp_ne (ι : A →+* ℂ) [IsTotallyComplex E] (j : E →+* F) (σ : F →+* A) :
    (embConj F ι σ).comp j ≠ σ.comp j := by
  intro h
  apply IsTotallyComplex.complexEmbedding_not_isReal (ι.comp (σ.comp j))
  ext x
  exact (map_embConj F ι σ (j x)).symm.trans (congrArg ι (DFunLike.congr_fun h x))

lemma not_sameCM_embConj (ι : A →+* ℂ) [IsCMField E] (j : E →+* F) (σ : F →+* A) :
    ¬SameCM σ (embConj F ι σ) :=
  fun h ↦ embConj_comp_ne ι j σ (h.symm.eq_comp_cm j)

end OAI.NumberTheory.Langlands

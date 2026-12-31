module

public import OAI.ArithmeticGeometry.Langlands.PClosure
public import OAI.NumberTheory.Langlands.PlacesBasic

/-!
# Restriction of local p-adic embeddings to global fields
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- Restriction of local embeddings. -/
def pEmbeddingRes : (Σ v : FinPlace F, PEmbedding p v.Comp) → (F →+* QpBar p)
  | ⟨_, τ⟩ => τ.1.comp (algebraMap _ _)

lemma pEmbeddingRes_apply (v : FinPlace F) (τ : PEmbedding p v.Comp) (x : F) :
    pEmbeddingRes ⟨v, τ⟩ x = τ.1 (algebraMap _ _ x) := rfl

lemma norm_pEmbeddingRes (v : FinPlace F) (τ : PEmbedding p v.Comp) (x : F) :
    ‖pEmbeddingRes ⟨v, τ⟩ x‖ = v.toPlace.abv x := by
  rw [pEmbeddingRes_apply, τ.2.norm_map_of_map_zero (map_zero _), Place.norm_algebraMap]

lemma pEmbeddingRes_injective : Function.Injective (pEmbeddingRes (F := F) (p := p)) := by
  rintro ⟨v, τ⟩ ⟨w, υ⟩ h
  have : v = w := by
    ext x
    rw [← FinPlace.abv_int_lt_one_iff, ← FinPlace.abv_int_lt_one_iff,
      ← norm_pEmbeddingRes v τ, h, norm_pEmbeddingRes]
  subst w
  congr 1
  exact Subtype.ext (DFunLike.coe_injective (v.toPlace.denseRange.equalizer
    τ.2.continuous υ.2.continuous (congrArg DFunLike.coe h)))

end OAI.ArithmeticGeometry.Langlands

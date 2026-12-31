module

public import OAI.NumberTheory.Langlands.DiffusePencil
public import Mathlib.Basic.ENNReal.Basic

/-! # Extended-length pencil lemma -/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac ENNReal

universe u

/-- Extension allowing higher grades of infinite length. -/
class HaveInfiniteDiffuse : Prop where
  monic {C : Ac.{u}} [Abel C] [Tensor C] [TensorExact C]
    (ℓ : Length C ℝ≥0∞) (faith : ℓ.Faithful)
    (tensor : ∀ X Y, ℓ (X ⊗ₒ Y) = ℓ X * ℓ Y)
    {L : C} (hl : ℓ L ≠ ⊤) {t : Mor L L} (ht : t.Diffuse)
    (E : ℕ → C) (hf : ℓ (E 0) ≠ ⊤)
    {d : ℕ} (s : (j : ℕ) → Fin d → Mor (E j) (E (j+1)))
    (hm : ∀ j, JointMono (s j))
    (hc : ∀ j i k, s j i ≫ₐ s (j+1) k = s j k ≫ₐ s (j+1) i) :
    Mor.Monic (∑ i : Fin d, s 0 i ⊗ₐ (t ^ (i : ℕ)))

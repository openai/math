module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Palette.PaletteFull
import OAI.NumberTheory.Langlands.AG.IntegralChart

/-!
# Testing a palette by its residue class
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory NumberTheory.Langlands.AG Space Sh

variable [LynFacts] [CurveAPI] [CurveBeam] {ℓ : ℕ} [Fact ℓ.Prime]
variable {K : Type} [Field K] [IsAlgClosed K]

lemma lyn_residue_card (inv : InvertibleOn (spec K) ℓ) :
    Nat.card ((residue etale (Lyn (spec K)) ℓ).H 2) = ℓ := by
  have := (Lyn.facts (spec K)).irreducible inferInstance inferInstance
  exact CurveBeam.top (CurveAPI.lyn _) (by infer_instance) inv

variable [IntegralBC] {X Z : Spc} {i : Z ⟶ X}

lemma Palette.detect (a : Palette ℓ i) (v : Lyn (spec K) ⟶ X)
    (h : ∀ n : ℕ,
      ∃ f : (Mu (Lyn (spec K)) (ℓ^(n+1))).Hom (residue etale _ ℓ),
        f.H 2 ((Mu X (ℓ^(n+1))).pullH v 2 ((Mu X (ℓ^(n+1))).R.π 2 (a.z n))) ≠ 0) :
    a.Paints v := by
  have e := lyn_residue_card ((a.inv.pull v).pull (Lyn.pole _ 0))
  intro _ W g k sq n
  obtain ⟨f,hf⟩ := h n
  obtain ⟨x,hx⟩ := (a.ink sq n).hit f
  have h' : (a.ink sq n).cls _ x ≠ 0 := by rw [hx]; exact hf
  intro y
  obtain ⟨t,rfl⟩ := mem_zmultiples_of_prime_card e h' (g' := y)
  exact ⟨t • x,map_zsmul ..⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

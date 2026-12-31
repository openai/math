module

public import OAI.NumberTheory.Langlands.BZ.Parabolic
public import OAI.NumberTheory.Langlands.BZ.WhittakerBasic

/-!
# Whittaker exactness and heredity of Whittaker dimension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open scoped TensorProduct

class WhTheory (K : Type) [NontriviallyNormedField K] : Prop where
  whPull_surjective [LocalFld K] [IsUltrametricDist K] {n : ℕ} {π τ : SmRep (MGL n K)}
      (ψ : AddCharacter K) (f : π.Hom τ) (hf : Function.Injective f) :
    Function.Surjective (whPull ψ f)
  wh_prodAt [LocalFld K] [IsUltrametricDist K] {a b n : ℕ} (h : a + b = n)
      {ψ : AddCharacter K} (hψ : ψ ≠ 1)
      (π : SmRep (MGL a K)) (τ : SmRep (MGL b K))
      [FiniteDimensional ℂ (wh ψ π)] [FiniteDimensional ℂ (wh ψ τ)] :
    Nonempty (wh ψ (prodAt h π τ) ≃ₗ[ℂ] (wh ψ π ⊗[ℂ] wh ψ τ))
  wh_prodAt_ne_bot_iff [LocalFld K] [IsUltrametricDist K] {a b n : ℕ} (h : a + b = n)
      {ψ : AddCharacter K} (hψ : ψ ≠ 1)
      (π : SmRep (MGL a K)) (τ : SmRep (MGL b K)) :
    wh ψ (prodAt h π τ) ≠ ⊥ ↔ wh ψ π ≠ ⊥ ∧ wh ψ τ ≠ ⊥

abbrev AllWhTheory : Prop := ∀ (K : Type) [NontriviallyNormedField K], WhTheory K

export WhTheory (
  whPull_surjective
  wh_prodAt
  wh_prodAt_ne_bot_iff)

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [WhTheory K]

lemma Whittaker_le_of_injective {n : ℕ} {π τ : SmRep (MGL n K)}
    (ψ : AddCharacter K) (f : π.Hom τ) (hf : Function.Injective f) :
    Whittaker ψ π ≤ Whittaker ψ τ :=
  Whittaker_le_of_whPull_surjective f (whPull_surjective ψ f hf)

end OAI.NumberTheory.Langlands.BZ

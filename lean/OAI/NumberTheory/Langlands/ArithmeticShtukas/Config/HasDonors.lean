module

public import OAI.NumberTheory.Langlands.DonorLaws
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plans

/-! Prescribe the label permutation via horizon density. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

variable {F : Type} [Field F] [NumberField F] (g : Config F)
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K] [DonorLaws K]

theorem hasDonors : HasDonors g K where
  «exists» σ S B := by
    obtain ⟨a, e⟩ := g.split.surjective_proj σ
    obtain ⟨x,rfl⟩ := TimeGroup.gal_surjective K a
    have h := (DonorLaws.horizon S B).range_subset_closure_image (g.frob (K := K)) ⟨x,e⟩
    rw [IsClosed.closure_eq (isClosed_discrete _)] at h
    obtain ⟨_, ⟨d, ⟨h₀,h₁⟩, rfl⟩, h⟩ := h
    exact ⟨d,h₀,h₁,h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

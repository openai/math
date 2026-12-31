module

public import OAI.NumberTheory.Langlands.Baire
import OAI.NumberTheory.Langlands.FRepMatrix

/-!
# Descent of continuous representations to finite coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


open Module

variable (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {L : Type} [NormedField L] [NormedAlgebra K L] [IsAlgClosure K L]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {X : FRep L G}

/-- Continuous representations admit models over all sufficiently large subextensions. -/
lemma IsContinuous.eventually_model (h : X.IsContinuous) :
    ∃ E₀ : IntermediateField K L, FiniteDimensional K E₀ ∧
      ∀ E : IntermediateField K L, E₀ ≤ E →
        ∃ Y : FRep E G, Y.IsContinuous ∧ (Y.baseChange L).Iso X := by
  obtain ⟨E₀, hE₀, hm⟩ := h.exists_finite_matrix K (finBasis L X)
  refine ⟨E₀, hE₀, fun E hE => ?_⟩
  obtain ⟨Y, hY⟩ := X.exists_map_iso_of_toMatrix (finBasis L X)
    (algebraMap E L) (fun g i j => ⟨⟨_, hE (hm g i j)⟩, rfl⟩)
  have he : Topology.IsInducing (algebraMap E L) := ⟨rfl⟩
  exact ⟨Y, (isContinuous_map_iff he).mp (hY.isContinuous_iff.mpr h), hY⟩

lemma IsContinuous.exists_finite_model (h : X.IsContinuous) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ Y : FRep E G, Y.IsContinuous ∧ (Y.baseChange L).Iso X := by
  obtain ⟨E, hE, hm⟩ := h.eventually_model K
  exact ⟨E, hE, hm E le_rfl⟩

end OAI.NumberTheory.Langlands.FRep

module

public import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteModel
import OAI.NumberTheory.Langlands.FRep.RestrictContinuous
import OAI.NumberTheory.Langlands.FRep.RestrictSplit
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Passage to rational coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep


variable (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {L : Type} [NormedField L] [NormedAlgebra K L] [IsAlgClosure K L]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {X : FRep L G}

/-- After summing conjugates there is a model over the base field. -/
lemma IsContinuous.exists_rational (h : X.IsContinuous) :
    ∃ Y : FRep K G, Y.IsContinuous ∧ ∃ (ι : Type) (_ : Finite ι) (σ : ι → Gal(L/K)),
      (∃ i, σ i = 1) ∧ (Y.baseChange L).Iso (pi fun i => X.map (σ i).toRingHom) := by
  obtain ⟨E, he, Z, hz, e⟩ := h.exists_finite_model K
  have : IsModuleTopology K E := isModuleTopologyOfFiniteDimensional
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  refine ⟨Z.restrictScalars K, hz.restrictScalars K, E →ₐ[K] L, inferInstance, ?_⟩
  have aux (i : E →ₐ[K] L) : ∃ σ : Gal(L/K), (i = E.val → σ = 1) ∧
      i.toRingHom = σ.toRingHom.comp (algebraMap E L) := by
    by_cases hi : i = E.val
    · subst i
      exact ⟨1, fun _ => rfl, rfl⟩
    refine ⟨AlgEquiv.ofBijective (i.liftNormal L) (AlgHom.normal_bijective K L L _),
      fun h => (hi h).elim, RingHom.ext fun x => ?_⟩
    exact (i.liftNormal_commutes L x).symm
  choose σ hσ hσ' using aux
  refine ⟨σ, ⟨_, hσ _ rfl⟩, (Z.baseChange_restrictScalars K L).trans (.pi fun i => ?_)⟩
  rw [hσ']
  exact (Z.map_map ..).symm.trans (e.map _)

end OAI.NumberTheory.Langlands.FRep

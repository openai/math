module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Continuous
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Finite local modules globalize up to direct summand

The image of the local absolute Galois group in the global absolute Galois
group is closed, not generally open. Rather than coinduce from this subgroup,
we extend a given finite module to an open subgroup and then coinduce.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory Topology Function _root_.Representation Representation

variable {R H G : Type} [CommRing R] [Group H] [Group G]
  [TopologicalSpace H] [TopologicalSpace G] (φ : H →ₜ* G)

section Unit
variable (hφ : IsOpenEmbedding φ) (X : CRep R H)

open Classical in
private def unitAux (g : G) : X →ₗ[R] X :=
  if h : ∃ t, φ t = g then X.ρ h.choose else 0

include hφ in
private theorem unitAux_pos (t : H) : unitAux φ X (φ t) = X.ρ t := by
  unfold unitAux
  split
  · rename_i h
    rw [hφ.injective h.choose_spec]
  · rename_i h
    exact (h ⟨_, rfl⟩).elim

private theorem unitAux_neg (g : G) (h : g ∉ φ.toMonoidHom.range) :
    unitAux φ X g = 0 :=
  _root_.dite_eq_right h

variable [IsTopologicalGroup G]

/-- Inclusion supported on the identity coset. -/
def coindUnit : X ⟶ (X.coind φ hφ).res φ where
  hom := (LinearMap.pi (unitAux φ X)).codRestrict _ fun x t g => by
    change unitAux φ X (φ t * g) x = X.ρ t (unitAux φ X g x)
    by_cases hg : g ∈ φ.toMonoidHom.range
    · obtain ⟨t', rfl⟩ := hg
      change unitAux φ X (φ t * φ t') x = X.ρ t (unitAux φ X (φ t') x)
      rw [← map_mul, unitAux_pos φ hφ, map_mul, Module.End.mul_apply]
      rw [unitAux_pos φ hφ X t']
    · rw [unitAux_neg φ X g hg, unitAux_neg, LinearMap.zero_apply, map_zero]
      exact (φ.toMonoidHom.range.mul_mem_cancel_left (show φ t ∈ _ from ⟨_, rfl⟩)).not.mpr hg
  comm t x := by
    ext g
    change unitAux φ X g (X.ρ t x) = unitAux φ X (g * φ t) x
    by_cases hg : g ∈ φ.toMonoidHom.range
    · obtain ⟨t', rfl⟩ := hg
      change unitAux φ X (φ t') _ = unitAux φ X (φ t' * φ t) x
      rw [← map_mul, unitAux_pos φ hφ, unitAux_pos φ hφ, map_mul, Module.End.mul_apply]
    · rw [unitAux_neg φ X g hg, unitAux_neg, LinearMap.zero_apply, LinearMap.zero_apply]
      exact (φ.toMonoidHom.range.mul_mem_cancel_right (show φ t ∈ _ from ⟨_, rfl⟩)).not.mpr hg
  cont := (continuous_induced_rng (f := Subtype.val)).mpr (continuous_pi fun g => by
    change Continuous (unitAux φ X g)
    unfold unitAux
    split
    · exact continuous_ρ continuous_const continuous_id'
    · exact continuous_const)

theorem coindUnit_apply (x : X) (t : H) :
    (coindUnit φ hφ X x).1 (φ t) = X.ρ t x := by
  change unitAux φ X _ x = _
  rw [unitAux_pos φ hφ]

theorem coindUnit_apply_of_notMem (x : X) (g : G) (hg : g ∉ φ.toMonoidHom.range) :
    (coindUnit φ hφ X x).1 g = 0 := by
  change unitAux φ X _ x = _
  rw [unitAux_neg φ X g hg, LinearMap.zero_apply]

@[reassoc]
theorem coindUnit_eval :
    coindUnit φ hφ X ≫ coindEval φ hφ X = 𝟙 X := by
  refine hom_ext fun x => ?_
  change (coindUnit φ hφ X x).1 1 = x
  simpa using coindUnit_apply φ hφ X x 1

end Unit

variable (X : CRep R H)

private theorem finite_target [Finite G] [DiscreteTopology G] [DiscreteTopology X] [Finite X]
    (h : φ.toMonoidHom.ker ≤ X.ρ.ker) :
    ∃ (Y : CRep R G), Finite Y ∧ DiscreteTopology Y ∧
      Nonempty (Retract X (Y.res φ)) ∧ ∃ ι : Type, Finite ι ∧ Nonempty ι ∧
        Nonempty (Y ≃ₗ[R] (ι → X)) := by
  let S := φ.toMonoidHom.range
  let ψ : H →ₜ* S := ⟨φ.toMonoidHom.rangeRestrict, φ.continuous.subtype_mk _⟩
  let i : S →ₜ* G := ⟨S.subtype, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := IsOpen.isOpenEmbedding_subtypeVal (isOpen_discrete _)
  have hψ : Surjective ψ.toMonoidHom := φ.toMonoidHom.rangeRestrict_surjective
  have hker : ψ.toMonoidHom.ker ≤ X.ρ.toHomUnits.ker := by
    intro t ht
    rw [MonoidHom.mem_ker] at ht ⊢
    exact Units.ext (h (congrArg Subtype.val ht))
  let τ := ψ.toMonoidHom.liftOfRightInverseAux _ (rightInverse_surjInv hψ) _ hker
  let X' : CRep R S := CRep.of ((Units.coeHom _).comp τ) continuous_of_discreteTopology
  have eqn (t : H) : X'.ρ (ψ t) = X.ρ t := congrArg Units.val
    (ψ.toMonoidHom.liftOfRightInverseAux_comp_apply _ (rightInverse_surjInv hψ) _ hker t)
  let a : Retract X (X'.res ψ) :=
    ⟨⟨LinearMap.id, fun t x => DFunLike.congr_fun (eqn t).symm x, continuous_id⟩,
      ⟨LinearMap.id, fun t x => DFunLike.congr_fun (eqn t) x, continuous_id⟩, hom_ext fun _ => rfl⟩
  let b : Retract X' ((X'.coind i hi).res i) :=
    ⟨coindUnit i hi X', coindEval i hi X', coindUnit_eval i hi X'⟩
  exact ⟨_, finite_coind i hi X', discrete_coind i hi X',
    ⟨a.trans (b.map (resFunctor ψ))⟩,
    _, inferInstance, inferInstance,
    ⟨(IsTransversal.standard _).equiv X'.ρ hi.injective⟩⟩

/-- A finite discrete representation of a subgroup of a profinite group extends
up to retract to a finite discrete representation of the ambient group.
Apply to the decomposition subgroup of a place. -/
theorem exists_retract_res [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] (hφ : IsInducing φ) [Finite X] [DiscreteTopology X] :
    ∃ (Y : CRep R G), Finite Y ∧ DiscreteTopology Y ∧
      Nonempty (Retract X (Y.res φ)) ∧ ∃ ι : Type, Finite ι ∧ Nonempty ι ∧
        Nonempty (Y ≃ₗ[R] (ι → X)) := by
  have h : ∀ᶠ g in 𝓝 (1 : H), ∀ x, X.ρ g x = x :=
    Filter.eventually_all.mpr eventually_fixed
  rw [hφ.nhds_eq_comap, map_one] at h
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨W, hWU, ho, h1⟩ := mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  let q : G →ₜ* G ⧸ N.toSubgroup :=
    ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have hk : (q.comp φ).toMonoidHom.ker ≤ X.ρ.ker := by
    intro t ht
    have ht' : φ t ∈ N := (QuotientGroup.eq_one_iff _).mp ht
    exact LinearMap.ext (h (hWU (hN ht')))
  obtain ⟨Y, hY, hd, hr, h⟩ := finite_target (q.comp φ) X hk
  exact ⟨Y.res q, hY, hd, hr, h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep

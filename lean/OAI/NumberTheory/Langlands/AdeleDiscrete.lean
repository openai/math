module

public import OAI.NumberTheory.Langlands.AdeleBasic

/-!
# Discreteness of principal adeles and ideles
-/

public section

noncomputable section

open NumberField IsDedekindDomain Topology Set

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

theorem mem_ringOfIntegers_iff (x : K) :
    x ∈ (algebraMap (𝓞 K) K).range ↔ ∀ v : FinPlace K, v.toPlace.abv x ≤ 1 := by
  constructor
  · rintro ⟨x, rfl⟩ v
    exact v.abv_int_le_one x
  · intro h
    exact HeightOneSpectrum.mem_integers_of_valuation_le_one K x
      (fun v : FinPlace K => (v.abv_le_one_iff x).mp (h v))

namespace Adele

open Langlands

variable (K)

/-- Principal adeles. -/
@[expose] def lattice : AddSubgroup (Adele K) :=
  (algebraMap K (Adele K)).toAddMonoidHom.range

theorem mem_lattice (x : Adele K) :
    x ∈ lattice K ↔ ∃ a, algebraMap K (Adele K) a = x := Iff.rfl

instance : DiscreteTopology (lattice K) := by
  let U : Set (Adele K) :=
    {x | ∀ v, x v ∈ v.ring} ∩ ⋂ v : InfinitePlace K, {x | ‖x v.toPlace‖ < 1}
  have hU : IsOpen U :=
    (RestrictedProduct.isOpen_forall_mem Place.isOpen_ring).inter
      (isOpen_iInter_of_finite (fun v => isOpen_lt (continuous_eval v.toPlace).norm
        continuous_const))
  apply discreteTopology_of_isOpen_singleton_zero
  have : (Subtype.val : lattice K → _) ⁻¹' U = {0} := by
    apply Subset.antisymm
    · rintro ⟨x, hx⟩ ⟨hf, hi⟩
      obtain ⟨x, rfl⟩ := (mem_lattice K _).mp hx
      obtain ⟨a, rfl⟩ : x ∈ (algebraMap (𝓞 K) K).range := by
        refine (mem_ringOfIntegers_iff x).mpr fun v => ?_
        rw [← Place.norm_algebraMap]
        exact hf v
      have hi' (v : InfinitePlace K) : v a < 1 := by
        change v.toPlace.abv a < 1
        rw [← Place.norm_algebraMap]
        exact mem_iInter.mp hi v
      let v : InfinitePlace K := Classical.ofNonempty
      have h : a = 0 := by
        by_contra ha
        exact (hi' v).not_ge (InfinitePlace.one_le_of_lt_one ha (fun _ _ => hi' _))
      exact Subtype.ext (by simp [h])
    · exact singleton_subset_iff.mpr (show (0 : Adele K) ∈ U by simp [U])
  rw [← this]
  exact hU.preimage continuous_subtype_val

theorem isClosed_lattice : IsClosed (lattice K : Set (Adele K)) :=
  AddSubgroup.isClosed_of_discreteTopology

theorem isDiscrete_range_algebraMap : IsDiscrete (range (algebraMap K (Adele K))) :=
  (isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology (lattice K)))

theorem isClosedEmbedding_diag [TopologicalSpace K] [DiscreteTopology K] :
    IsClosedEmbedding (algebraMap K (Adele K)) := by
  let e : K ≃ₜ lattice K :=
    { Equiv.ofInjective _ (algebraMap K (Adele K)).injective with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact (isClosed_lattice K).isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

end Adele

namespace Idele

variable (K)

instance : DiscreteTopology (principal K).range := by
  let f : (principal K).range → Adele.lattice K :=
    fun x => ⟨x.val.val, by obtain ⟨_, y, rfl⟩ := x; exact ⟨y, rfl⟩⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · exact (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  · exact fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h))

theorem isClosed_range_principal :
    IsClosed ((principal K).range : Set (Idele K)) :=
  Subgroup.isClosed_of_discreteTopology

end Idele

namespace IdeleClass

variable (K)

instance : T2Space (IdeleClass K) :=
  inferInstanceAs (T2Space (Idele K ⧸ (Idele.principal K).range))

instance : LocallyCompactSpace (IdeleClass K) :=
  inferInstanceAs (LocallyCompactSpace (Idele K ⧸ (Idele.principal K).range))

end IdeleClass

end OAI.NumberTheory.Langlands

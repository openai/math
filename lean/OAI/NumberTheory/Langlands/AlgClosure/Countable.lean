module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Discrete
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Countability for absolute Galois groups

Over a countable perfect field the algebraic closure is countable and the absolute
Galois group is second-countable. We give instances for number fields.
-/

public section

open Cardinal TopologicalSpace Filter Topology

namespace OAI.NumberTheory.Langlands.AlgClosure

variable (K : Type) [Field K]

lemma countable_of_countable [Countable K] : Countable (AlgClosure K) :=
  mk_le_aleph0_iff.mp <|
    (Algebra.IsAlgebraic.cardinalMk_le_max K (AlgClosure K)).trans
      (max_le (mk_le_aleph0_iff.mpr inferInstance) le_rfl)

lemma secondCountable_of_countable [Countable K] [PerfectField K] :
    SecondCountableTopology (AbsGal K) := by
  have := countable_of_countable K
  let : TopologicalSpace (AlgClosure K) := ⊥
  have : DiscreteTopology (AlgClosure K) := ⟨rfl⟩
  have hc : Continuous (fun (σ : AbsGal K) (x : AlgClosure K) => σ x) := by
    refine continuous_pi fun x => continuous_iff_continuousAt.mpr fun σ => ?_
    rw [ContinuousAt,
      show 𝓝 (σ x) = pure (σ x) from congrFun (nhds_discrete _) _, tendsto_pure]
    have h : ∀ᶠ τ in 𝓝 (1 : AbsGal K), τ x = x :=
      (stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds (Subgroup.one_mem _)
    have ht : Tendsto (fun τ => σ⁻¹ * τ) (𝓝 σ) (𝓝 (1 : AbsGal K)) := by
      have hm : Continuous (fun τ => σ⁻¹ * τ) := continuous_const.mul continuous_id'
      simpa using hm.tendsto σ
    filter_upwards [ht.eventually h] with τ hτ
    change σ.symm (τ x) = x at hτ
    rw [AlgEquiv.symm_apply_eq] at hτ
    exact hτ
  exact (hc.isClosedEmbedding DFunLike.coe_injective).isEmbedding.secondCountableTopology

variable [NumberField K]

private lemma countable_nf : Countable K :=
  mk_le_aleph0_iff.mp <|
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ K).trans
      (max_le (mk_le_aleph0_iff.mpr inferInstance) le_rfl)

instance : Countable (AlgClosure K) :=
  haveI := countable_nf K
  countable_of_countable K

instance : SecondCountableTopology Gal(AlgClosure K/K) :=
  haveI := countable_nf K
  secondCountable_of_countable K

end OAI.NumberTheory.Langlands.AlgClosure

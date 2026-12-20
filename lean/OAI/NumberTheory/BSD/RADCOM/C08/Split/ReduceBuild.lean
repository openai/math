module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Reduce
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Subgroup
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncInit
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncProof
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Reduction to exchangeably alignable groups
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet


private theorem unitary_compact (A : Type) [NormedRing A] [StarRing A] [CStarRing A]
    [ProperSpace A] : CompactSpace (unitary A) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : A) 1).of_isClosed_subset isClosed_unitary ?_
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Exchange.norm_unit (⟨a, ha⟩ : unitary A)

public theorem reduceTask : ReduceTask where
  reduce := by
    intro C _ _ _ _ _ _ h
    constructor
    intro G _ _ _ _ _ _ _ V _ _ _ ψ hc hinj X hx L hL
    let := TopologicalSpace.metrizableSpaceMetric G
    borelize (V →L[ℝ] V)
    let f : G →* unitary (V →L[ℝ] V) :=
      Unitary.linearIsometryEquiv.symm.toMonoidHom.comp ψ
    have e : MeasurableEmbedding f := by
      refine Continuous.measurableEmbedding ?_
        (Unitary.linearIsometryEquiv.symm.injective.comp hinj)
      exact continuous_induced_rng.mpr (continuous_clm_apply.mpr hc)
    let := unitary_compact (V →L[ℝ] V)
    apply of_group_embedding f e hx
    exact h (unitary (V →L[ℝ] V)) ⟨Exchange.u_dist_left, Exchange.u_dist_right⟩
      Exchange.unitary_alignable hx _ (cocycle_map _ e.measurable hL)

end OAI.NumberTheory.BSD.RADCOM.Split

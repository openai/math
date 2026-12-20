module

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Ortho

open Set Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def op (g : V ≃ₗᵢ[ℝ] V) : V →L[ℝ] V := g

theorem op_inj : Function.Injective (op (V := V)) := by
  intro g h e
  apply LinearIsometryEquiv.ext
  intro x
  exact DFunLike.congr_fun e x

instance : MetricSpace (V ≃ₗᵢ[ℝ] V) := MetricSpace.induced op op_inj inferInstance

instance : MeasurableSpace (V ≃ₗᵢ[ℝ] V) := borel _

instance : BorelSpace (V ≃ₗᵢ[ℝ] V) := ⟨rfl⟩

theorem op_embedding : IsEmbedding (op (V := V)) := ⟨⟨rfl⟩, op_inj⟩

theorem continuous_apply : Continuous fun p : (V ≃ₗᵢ[ℝ] V) × V => p.1 p.2 := by
  change Continuous (fun p : (V ≃ₗᵢ[ℝ] V) × V => op p.1 p.2)
  exact (op_embedding.continuous.comp continuous_fst).clm_apply continuous_snd

instance : ContinuousEval (V ≃ₗᵢ[ℝ] V) V V := ⟨continuous_apply⟩

variable [FiniteDimensional ℝ V]

instance : CompactSpace (V ≃ₗᵢ[ℝ] V) where
  isCompact_univ := by
    have closed : IsClosed (range (op (V := V))) := by
      have : range (op (V := V)) = { f | ∀ x, ‖f x‖ = ‖x‖ } := by
        ext f
        constructor
        · rintro ⟨g,rfl⟩ x; exact g.norm_map x
        · intro hf
          exact ⟨(show V →ₗᵢ[ℝ] V from ⟨f.toLinearMap,hf⟩).toLinearIsometryEquiv rfl, rfl⟩
      rw [this, ofPred_forall]
      exact isClosed_iInter fun x =>
        isClosed_eq (continuous_id.clm_apply continuous_const).norm continuous_const
    rw [op_embedding.isCompact_iff, image_univ]
    have := FiniteDimensional.proper ℝ (V →L[ℝ] V)
    apply (isCompact_closedBall 0 1).of_isClosed_subset closed
    rintro _ ⟨g,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact g.toLinearIsometry.norm_toContinuousLinearMap_le

theorem continuous_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {f : X → Y} (h : IsClosed {p : X × Y | p.2 = f p.1}) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have k := isClosedMap_fst_of_compactSpace _ (h.inter (hs.preimage continuous_snd))
  convert k using 1
  ext x
  simp

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → V ≃ₗᵢ[ℝ] V} :
    Continuous f ↔ ∀ x : V, Continuous fun z => f z x := by
  refine ⟨fun h x => h.eval continuous_const, fun h => continuous_graph ?_⟩
  have e (a b : V ≃ₗᵢ[ℝ] V) : a = b ↔ ∀ x, a x = b x :=
    ⟨by rintro rfl; exact fun _ => rfl, LinearIsometryEquiv.ext⟩
  simp only [e, ofPred_forall]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_snd.eval continuous_const) ((h x).comp continuous_fst)

instance : ContinuousMul (V ≃ₗᵢ[ℝ] V) :=
  ⟨continuous_iff.mpr fun _ => continuous_fst.eval (continuous_snd.eval continuous_const)⟩

instance : ContinuousInv (V ≃ₗᵢ[ℝ] V) :=
  ⟨continuous_graph (by
    simp only [eq_inv_iff_mul_eq_one]
    exact isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)⟩

instance : IsTopologicalGroup (V ≃ₗᵢ[ℝ] V) where

end OAI.NumberTheory.BSD.RADCOM.Ortho

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Star.Unitary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

/-- Rotations used to pose a packet request. -/
abbrev Frame := Base ≃ₗᵢ[ℝ] Base

def Frame.operator : Frame ≃* unitary (Base →L[ℝ] Base) :=
  Unitary.linearIsometryEquiv.symm

scoped instance : TopologicalSpace Frame := .induced Frame.operator inferInstance

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Frame (operator)
open Topology

private lemma inducing : IsInducing operator := ⟨rfl⟩

scoped instance : SecondCountableTopology Frame := inducing.secondCountableTopology

scoped instance : T2Space Frame :=
  (show IsEmbedding operator from ⟨inducing,operator.injective⟩).t2Space

private local instance : ContinuousStar (Base →L[ℝ] Base) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

scoped instance : IsTopologicalGroup Frame where
  continuous_mul := by
    apply inducing.continuous_iff.2
    simp only [Function.comp_def,map_mul]
    exact (inducing.continuous.comp continuous_fst).mul (inducing.continuous.comp continuous_snd)
  continuous_inv := by
    apply inducing.continuous_iff.2
    simp only [Function.comp_def,map_inv]
    exact inducing.continuous.inv

scoped instance : CompactSpace Frame := by
  constructor
  rw [inducing.isCompact_iff, Set.image_univ, operator.surjective.range_eq]
  rw [isCompact_univ_iff]
  apply isCompact_iff_compactSpace.1
  refine (isCompact_sphere 0 1).of_isClosed_subset isClosed_unitary ?_
  intro x hx
  rw [Metric.mem_sphere, dist_zero_right]
  exact CStarRing.norm_coe_unitary ⟨x,hx⟩

scoped instance : MeasurableSpace Frame := borel Frame
scoped instance : BorelSpace Frame := ⟨rfl⟩

scoped instance : ContinuousEval Frame Base Base where
  continuous_eval := by
    have : Continuous (fun p : Frame × Base ↦ (operator p.1).val) :=
      continuous_subtype_val.comp (inducing.continuous.comp continuous_fst)
    exact this.clm_apply continuous_snd

open MeasureTheory

/-- Haar probability. Use `open scoped Packet` for the instances on Frame. -/
def haar : Measure Frame :=
  (Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩).inv

instance : IsProbabilityMeasure haar where
  measure_univ := by
    rw [haar, Measure.inv_apply]
    exact Measure.haarMeasure_self

instance : haar.IsMulRightInvariant := by unfold haar; infer_instance

/-- Rotate an axis. -/
def Frame.turn (u : Frame) (e : Axis) : Axis :=
  ⟨u e.val, (u.norm_map _).trans e.prop⟩

@[simp] lemma Frame.turn_val (u : Frame) (e : Axis) : (u.turn e).val = u e.val := rfl

@[simp] lemma Frame.turn_mul (u v : Frame) (e : Axis) :
    (u*v).turn e = u.turn (v.turn e) := rfl

lemma Frame.continuous_turn (e : Axis) : Continuous (fun u : Frame => u.turn e) :=
  (continuous_id.eval continuous_const).subtype_mk _
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

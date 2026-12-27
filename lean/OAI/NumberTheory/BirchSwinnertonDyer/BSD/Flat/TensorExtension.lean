module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Midpoint
import Mathlib.Topology.MetricSpace.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.CrossingIneq.Rigidity

/-! Pass to completion and obtain a complete CAT(0) extension from the finite
midpoint property, preserving membership in a closed class. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

open Set _root_.Filter Filter Topology CAT
variable [Field K]

namespace ClassTF

variable (C : ClassTF K)

private theorem seq_dense [PseudoMetricSpace Q] {f : P → Q} (h : DenseRange f) (x : Q) :
    ∃ u : ℕ → P, Tendsto (fun n => f (u n)) atTop (𝓝 x) := by
  obtain ⟨v,hv,e⟩ := mem_closure_iff_seq_limit.mp (h x)
  choose u hu using hv
  exact ⟨u, by simpa only [hu]⟩

/-- Extend along a dense map that preserves distances. -/
theorem extend_dense [PseudoMetricSpace Q] {F : TF P K} (hF : C F)
    (f : P → Q) (hf : DenseRange f) (hd : ∀ x y, F.dist x y = dist (f x) (f y)) :
    ∃ G : TF Q K, C G ∧ G.Realizes ∧ G.pull f = F := by
  choose u hu using seq_dense hf
  let b (n : ℕ) := F.pull (fun x => u x n)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hbd (x y) : Tendsto (fun n => (b n).dist x y) ↑U (𝓝 (dist x y)) := by
    simp only [b,TF.pull_dist,hd]
    exact ((hu x).dist (hu y)).mono_left (Ultrafilter.of_le _)
  obtain ⟨G,hG⟩ := TF.ultralimit U b
    (fun x => ⟨F.logVal x,Eventually.of_forall fun _ => le_rfl⟩)
    (fun x y => by
      obtain ⟨B,hB⟩ := exists_gt (dist x y)
      exact ⟨B,(hbd x y).eventually (ge_mem_nhds hB)⟩)
  refine ⟨G,(C.closed Q).mem_of_tendsto hG (Eventually.of_forall fun n => C.pull hF _),
    fun x y => tendsto_nhds_unique (((TF.continuous_dist x y).tendsto _).comp hG) (hbd x y),
    tendsto_nhds_unique (((TF.continuous_pull f).tendsto _).comp hG) ?_⟩
  have ha (p) : Tendsto (fun n => F.dist (u (f p) n) (id p)) ↑U (𝓝 0) := by
    simp only [hd]
    exact (tendsto_iff_dist_tendsto_zero.mp (hu (f p))).mono_left (Ultrafilter.of_le _)
  simpa only [Function.comp_def,b,TF.pull_pull,TF.pull_id] using TF.tendsto_pull tendsto_const_nhds ha

end ClassTF

/-- Dense pullback detects a functional. -/
theorem TF.eq_of_dense [PseudoMetricSpace Q]
    {F G : TF Q K} (hF : F.Realizes) (hG : G.Realizes)
    (f : P → Q) (hf : DenseRange f) (e : F.pull f = G.pull f) : F = G := by
  choose u hu using ClassTF.seq_dense hf
  have ht : Tendsto (fun n x => f (u x n)) atTop (𝓝 id) := tendsto_pi_nhds.mpr hu
  rw [← F.pull_id, ← G.pull_id]
  refine tendsto_nhds_unique ((hF.continuous_pull.tendsto _).comp ht)
    (((hG.continuous_pull.tendsto _).comp ht).congr' (Eventually.of_forall fun n => ?_))
  simpa using congrArg (fun H => pull H (fun x => u x n)) e.symm

section

variable [MetricSpace Q] {F : TF Q K}

theorem TF.Realizes.cat0 (hF : F.Realizes) (hm : HasMix Q) : CAT0 Q := by
  have := hF.busemann hm
  exact CrossingIneq.cat0 hF.crossing

theorem TF.Realizes.cat0_mid (hF : F.Realizes) [CompleteSpace Q] (hm : HasMid Q) :
    CAT0 Q :=
  hF.cat0 hm.hasMix

theorem TF.Realizes.hasMid_of_dense (hF : F.Realizes) [CompleteSpace Q]
    (f : P → Q) (hf : DenseRange f)
    (h : ∀ x y, ∃ z, IsMix (1/2) (f x) (f y) z) : HasMid Q := by
  intro x y
  obtain ⟨a,ha⟩ := ClassTF.seq_dense hf x
  obtain ⟨b,hb⟩ := ClassTF.seq_dense hf y
  choose z hz using fun n => h (a n) (b n)
  have hc : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨A,hA⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq ε hε
    obtain ⟨B,hB⟩ := Metric.cauchySeq_iff.mp hb.cauchySeq ε hε
    refine ⟨max A B, fun m hm n hn => ?_⟩
    have e := F.dist_convex in_half ((hF.between_iff ..).mpr (hz m))
      ((hF.between_iff ..).mpr (hz n))
    unfold Realizes at hF
    simp only [hF] at e
    linarith only [e,hA m (by omega) n (by omega),hB m (by omega) n (by omega)]
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨c,
    le_of_tendsto_of_tendsto' (ha.dist hc) ((ha.dist hb).const_mul _) (fun n => (hz n).1),
    le_of_tendsto_of_tendsto' (hc.dist hb) ((ha.dist hb).const_mul _) (fun n => (hz n).2)⟩

end

namespace ClassTF

open UniformSpace

theorem complete (C : ClassTF K) {F : TF P K} (hF : C F) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X)
      (G : TF X K) (f : P → X), C G ∧ G.Realizes ∧ G.pull f = F ∧ DenseRange f := by
  let := F.pseudoMetricSpace
  obtain ⟨G,hG,r,e⟩ := C.extend_dense hF ((↑) : P → Completion P)
    Completion.denseRange_coe (fun x y => (Completion.dist_eq x y).symm)
  exact ⟨_, inferInstance, inferInstance, G, _, hG,r,e,Completion.denseRange_coe⟩

namespace Midpoint

/-- Given the finite midpoint property, extend to a complete CAT(0)
space carrying the same class of tensor functionals. -/
theorem extend {C : ClassTF K} (hmid : C.Midpoint) {F : TF P K} (hF : C F) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : CAT0 X)
      (G : TF X K) (f : P → X), C G ∧ G.Realizes ∧ G.pull f = F := by
  obtain ⟨H,hH,e,m⟩ := hmid.tree hF
  obtain ⟨X,_,_,G,f,hG,r,rfl,d⟩ := C.complete hH
  refine ⟨X,inferInstance,inferInstance,?_,G,_,hG,r,(G.pull_pull _ _).symm.trans e⟩
  apply r.cat0_mid
  exact r.hasMid_of_dense f d fun x y =>
    ⟨_, (r.between_iff ..).mp ((G.pull_between ..).mp (m x y))⟩

end Midpoint
end ClassTF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

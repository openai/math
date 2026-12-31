module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.Completion

/-!
# Integration in locally convex spaces
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter MeasureTheory

namespace OAI.Analysis.Langlands

universe u

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Strong measurability and integrability of each continuous seminorm.
A sufficient condition for vector integration in a complete locally convex space. -/
structure LCIntegrable (f : X → E) (μ : Measure X) : Prop where
  meas : AEStronglyMeasurable f μ
  seminorm : ∀ p : Seminorm ℝ E, Continuous p → Integrable (fun x ↦ p (f x)) μ

/-- `y` represents the vector integral of `f`. -/
structure HasLCIntegral (f : X → E) (y : E) (μ : Measure X) : Prop where
  lcIntegrable : LCIntegrable f μ
  dual : ∀ L : E →L[ℝ] ℝ, L y = ∫ x, L (f x) ∂μ

variable {f : X → E} {y : E}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma LCIntegrable.clm (hf : LCIntegrable f μ) (L : E →L[ℝ] F) :
    Integrable (fun x ↦ L (f x)) μ := by
  have h := hf.seminorm ((normSeminorm ℝ F).comp L.toLinearMap) L.continuous.norm
  exact h.mono' (L.continuous.comp_aestronglyMeasurable hf.meas) (Eventually.of_forall fun _ ↦ le_rfl)

lemma HasLCIntegral.clm [CompleteSpace F] (hf : HasLCIntegral f y μ) (L : E →L[ℝ] F) :
    L y = ∫ x, L (f x) ∂μ := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun M ↦ ?_
  rw [← M.integral_comp_comm (hf.lcIntegrable.clm L)]
  exact hf.dual (M.comp L)

/-- Realize a seminorm as the norm of a map into a Banach space. -/
private lemma seminorm_factor {V : Type u} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V) :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : CompleteSpace G)
      (L : V →ₗ[ℝ] G), ∀ x, p x = ‖L x‖ := by
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ V := { norm_smul_le := fun a x ↦ le_of_eq (map_smul_eq_mul p a x) }
  exact ⟨UniformSpace.Completion V, inferInstance, inferInstance, inferInstance,
    (UniformSpace.Completion.toComplL (S := ℝ)).toLinearMap,
    fun x ↦ (UniformSpace.Completion.norm_coe x).symm⟩

lemma exists_banach_norm [IsTopologicalAddGroup E] (p : Seminorm ℝ E) (hp : Continuous p) :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : CompleteSpace G)
      (L : E →L[ℝ] G), ∀ x, p x = ‖L x‖ := by
  obtain ⟨G, _, _, _, L, h⟩ := seminorm_factor p
  refine ⟨G, ‹_›, ‹_›, ‹_›, ⟨L, ?_⟩, h⟩
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  simpa only [← h, map_zero] using hp.tendsto 0

lemma HasLCIntegral.seminorm_le [IsTopologicalAddGroup E]
    (hf : HasLCIntegral f y μ) (p : Seminorm ℝ E) (hp : Continuous p) :
    p y ≤ ∫ x, p (f x) ∂μ := by
  obtain ⟨G, _, _, _, L, h⟩ := exists_banach_norm p hp
  simp only [h, hf.clm L]
  exact norm_integral_le_integral_norm _

private lemma comap_neBot [CompleteSpace F] (hf : LCIntegrable f μ) (L : E →L[ℝ] F) :
    (comap L (𝓝 (∫ x, L (f x) ∂μ))).NeBot := by
  let S := L.range.topologicalClosure
  have : IsClosed (S : Set F) := isClosed_closure
  have hzero (x) : S.mkQL (L (f x)) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr (L.range.le_topologicalClosure ⟨_, rfl⟩)
  have h : (∫ x, L (f x) ∂μ) ∈ closure (Set.range L) := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQL _ = _
    rw [← S.mkQL.integral_comp_comm (hf.clm L)]
    simp only [hzero, integral_zero]
  refine comap_neBot_iff.mpr fun t ht ↦ ?_
  obtain ⟨_, hx, x, rfl⟩ := mem_closure_iff_nhds.mp h t ht
  exact ⟨x, hx⟩

/-- Nontrivial filter converging to the Bochner integral after each
Banach-valued continuous linear map. -/
private lemma exists_filter (hf : LCIntegrable f μ) :
    ∃ l : Filter E, l.NeBot ∧
      ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
        (L : E →L[ℝ] G), Tendsto L l (𝓝 (∫ x, L (f x) ∂μ)) := by
  let ι := {l : Filter E // ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
    (_ : CompleteSpace G) (L : E →L[ℝ] G), l = comap L (𝓝 (∫ x, L (f x) ∂μ))}
  have : Nonempty ι :=
    ⟨⟨_, ULift ℝ, inferInstance, inferInstance, inferInstance, 0, rfl⟩⟩
  refine ⟨⨅ l : ι, l.val, iInf_neBot_of_directed' ?_ ?_, fun G i j k L ↦
    tendsto_iff_comap.mpr (iInf_le _ (⟨_, G, i, j, k, L, rfl⟩ : ι))⟩
  · rintro ⟨_, G, _, _, _, L, rfl⟩ ⟨_, H, _, _, _, M, rfl⟩
    have he : ∫ x, (L.prod M) (f x) ∂μ = (∫ x, L (f x) ∂μ, ∫ x, M (f x) ∂μ) :=
      integral_pair (hf.clm L) (hf.clm M)
    refine ⟨⟨_, G × H, inferInstance, inferInstance, inferInstance, L.prod M, rfl⟩, ?_, ?_⟩
    · simp only [he, ge_iff_le, ← tendsto_iff_comap]
      exact (continuous_fst.tendsto _).comp tendsto_comap
    · simp only [he, ge_iff_le, ← tendsto_iff_comap]
      exact (continuous_snd.tendsto _).comp tendsto_comap
  · rintro ⟨_, G, _, _, _, L, rfl⟩
    exact comap_neBot hf L

/-- Existence of the vector integral. -/
lemma LCIntegrable.exists_integral {V : Type u} [AddCommGroup V] [Module ℝ V]
    [UniformSpace V] [IsUniformAddGroup V] [PolynormableSpace ℝ V] [CompleteSpace V]
    {g : X → V} (hg : LCIntegrable g μ) :
    ∃ y, HasLCIntegral g y μ := by
  obtain ⟨l, hl, ht⟩ := exists_filter hg
  have hc : Cauchy l := by
    refine ⟨hl, ?_⟩
    rw [uniformity_eq_comap_nhds_zero, ← tendsto_iff_comap,
      (PolynormableSpace.withSeminorms ℝ V).tendsto_nhds]
    rintro ⟨p, hp⟩ ε hε
    obtain ⟨G, _, _, _, L, h⟩ := exists_banach_norm p hp
    have hlim : Tendsto (fun x ↦ ‖L x.2 - L x.1‖) (l ×ˢ l) (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, norm_zero] using
        (((ht G L).comp tendsto_snd).sub ((ht G L).comp tendsto_fst)).norm
    simpa only [sub_zero, h, map_sub] using hlim.eventually (gt_mem_nhds hε)
  obtain ⟨y, hy⟩ := cauchy_iff_exists_le_nhds.mp hc
  refine ⟨y, hg, fun L ↦ ?_⟩
  let i : ℝ ≃ₗᵢ[ℝ] ULift.{u} ℝ := ⟨ULift.moduleEquiv.symm, fun _ ↦ rfl⟩
  apply i.injective
  change _ = i.toLinearIsometry.toContinuousLinearMap _
  rw [← i.toLinearIsometry.toContinuousLinearMap.integral_comp_comm (hg.clm L)]
  let M := i.toLinearIsometry.toContinuousLinearMap.comp L
  exact tendsto_nhds_unique ((M.continuous.tendsto y).mono_left hy) (ht _ M)

lemma lcIntegrable_of_withSeminorms {ι : Type*} {p : SeminormFamily ℝ E ι}
    (hp : WithSeminorms p) (hm : AEStronglyMeasurable f μ)
    (hi : ∀ i, Integrable (fun x ↦ p i (f x)) μ) : LCIntegrable f μ := by
  classical
  refine ⟨hm, fun q hq ↦ ?_⟩
  obtain ⟨s, C, -, h⟩ := q.bound_of_continuous hp hq
  have hs (s : Finset ι) : Integrable (fun x ↦ s.sup p (f x)) μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      simpa using! (hi i).sup ih
  refine ((hs s).const_mul (C : ℝ)).mono' (hq.comp_aestronglyMeasurable hm)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (apply_nonneg q _)]
  exact h (f x)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

lemma LCIntegrable.map (hf : LCIntegrable f μ) (L : E →L[ℝ] V) :
    LCIntegrable (fun x ↦ L (f x)) μ :=
  ⟨L.continuous.comp_aestronglyMeasurable hf.meas, fun p hp ↦
    hf.seminorm (p.comp L.toLinearMap) (hp.comp L.continuous)⟩

lemma HasLCIntegral.map (hf : HasLCIntegral f y μ) (L : E →L[ℝ] V) :
    HasLCIntegral (fun x ↦ L (f x)) (L y) μ :=
  ⟨hf.lcIntegrable.map L, fun M ↦ hf.dual (M.comp L)⟩

lemma HasLCIntegral.unique [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    (hf : HasLCIntegral f y μ) {z} (hz : HasLCIntegral f z μ) : y = z :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦
    (hf.dual L).trans (hz.dual L).symm

end OAI.Analysis.Langlands

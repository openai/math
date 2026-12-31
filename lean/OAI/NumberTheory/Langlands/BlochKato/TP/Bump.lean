module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gentle
public import OAI.NumberTheory.Langlands.Profile.Zoom
public import OAI.LieTheory.Langlands.SmoothDefs
import OAI.NumberTheory.Langlands.BlochKato.TP.GentleOps
import OAI.LieTheory.Langlands.IBP
import OAI.NumberTheory.Langlands.LieAlg.LieProd
import OAI.NumberTheory.Langlands.CylExtend
import OAI.LieTheory.Langlands.Bump
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth depth profiles and gentle bumps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open LieTheory.Langlands

open scoped NNReal

attribute [local instance 100] LieRing.ofAssociativeRing

open TimeGroup Set _root_.MeasureTheory

theorem tangent_bridge (K : Type) [Group K] [TopologicalSpace K] [IsMatrixLie K] :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ Z : LieAlg (TimeGroup K), ∃ (t : ℝ) (X : LieAlg K),
        LieAlg.exp Z = (.ofAdd t, LieAlg.exp X) ∧ |t| + ‖X‖ ≤ C * ‖Z‖) ∧
      (∀ (t : ℝ) (X : LieAlg K), ∃ Z : LieAlg (TimeGroup K),
        LieAlg.exp Z = (.ofAdd t, LieAlg.exp X) ∧ ‖Z‖ ≤ C * (|t| + ‖X‖)) := by
  let e : LieAlg (TimeGroup K) ≃L[ℝ] ℝ × LieAlg K :=
    ((LieAlg.prodEquiv _ K).toLinearEquiv.trans
      (LieAlg.equivReal.toLinearEquiv.prodCongr (.refl _ _))).toContinuousLinearEquiv
  have he (Z : LieAlg (TimeGroup K)) :
      LieAlg.exp Z = (.ofAdd (e Z).1, LieAlg.exp (e Z).2) := by
    rw [LieAlg.exp_prod, LieAlg.exp_real]; rfl
  let C := max (max 1 (2 * ‖e.toContinuousLinearMap‖)) ‖e.symm.toContinuousLinearMap‖
  refine ⟨C, (le_max_left ..).trans (le_max_left ..), ?_, ?_⟩
  · intro Z
    refine ⟨_,_,he Z, ?_⟩
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ 2 * ‖e Z‖ := by rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..)
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (e.toContinuousLinearMap.le_opNorm Z) (by norm_num)).trans
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) (norm_nonneg _)
  · intro t X
    refine ⟨e.symm (t,X), by rw [he, e.apply_symm_apply], ?_⟩
    exact (e.symm.toContinuousLinearMap.le_opNorm (t,X)).trans
      (mul_le_mul (le_max_right ..)
        (max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (abs_nonneg _)))
        (norm_nonneg _) (by unfold C; positivity))


theorem compact_dilation {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    {f : G → ℝ} (hf : IsC 1 f) (hc : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ g X, |f (g * LieAlg.exp X) - f g| ≤ C * ‖X‖ := by
  obtain ⟨C,hC⟩ := hc.leftD.exists_bound_of_continuous
    (hf.leftD (m := 0) (by simp)).continuous
  refine ⟨_, (norm_nonneg _).trans (hC 1), fun g X ↦ ?_⟩
  simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hf.hasDerivAt_exp one_ne_zero X g t).hasDerivWithinAt)
    (fun _ _ ↦ (ContinuousLinearMap.le_opNorm (leftD f _) X).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg X)))
    (mem_univ 0) (mem_univ 1)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

omit [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] in
theorem GentleAt.of_isC {q : LieQuotient K} {f : TimeGroup q.G → ℝ} {F : Profile K}
    (hf : IsC 1 f) (hc : HasCompactSupport f)
    (he : ∀ x, F x = f (TimeGroup.map q.proj x)) : GentleAt q F := by
  obtain ⟨B,B0,hB⟩ := compact_dilation hf hc
  obtain ⟨C,C1,_,hC⟩ := tangent_bridge q.G
  obtain ⟨D,hD⟩ := F.bdd
  have h0 : 0 ≤ max D (B*C) :=
    ((norm_nonneg _).trans (hD 1)).trans (le_max_left ..)
  refine EdgeShape.gentleAt ⟨h0, le_rfl, fun x ↦
    ((le_abs_self _).trans (hD x)).trans (le_max_left ..), ?_⟩
  intro x y X hy
  obtain ⟨Z,e,hZ⟩ := hC y.1.toAdd X
  have ey : TimeGroup.map q.proj y = LieAlg.exp Z := by rw [e, ← hy]; rfl
  rw [he, he, map_mul, ey]
  apply ((hB _ _).trans (mul_le_mul_of_nonneg_left hZ B0)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans
    (le_mul_of_one_le_right h0 (Real.one_le_exp (by norm_num)))) (by positivity)

theorem gentle_urysohnAt (q : LieQuotient K) {s U : Set (TimeGroup q.G)}
    (hs : IsCompact s) (hu : IsOpen U) (h : s ⊆ U) :
    ∃ F : Profile K, GentleAt q F ∧ (∀ x, F x ≤ 1) ∧
      (∀ x, TimeGroup.map q.proj x ∈ s → F x = 1) ∧
      ∀ x, 0 < F x → TimeGroup.map q.proj x ∈ U := by
  obtain ⟨f,hf,hc,ht,hb,he⟩ := exists_smooth_tsupport hs (hu.mem_nhdsSet.mpr h)
  have cm := hf.continuous.comp (map_continuous (map q.proj))
  have hc' := (cylTest_map ⟨hf,hc⟩ q.proj).hasCompactSupport
  refine ⟨⟨_, ⟨cm.measurable, hc', hc'.exists_bound_of_continuous cm⟩, fun _ ↦ (hb _).1⟩,
    GentleAt.of_isC (hf.of_le (by simp)) hc (fun _ ↦ rfl), fun _ ↦ (hb _).2,
    fun _ hx ↦ subset_of_mem_nhdsSet he hx, fun _ hx ↦ ht (subset_tsupport _ hx.ne')⟩

variable [T2Space K]

theorem gentle_urysohn {s U : Set (TimeGroup K)} (hs : IsCompact s) (hu : IsOpen U) (h : s ⊆ U) :
    ∃ F : Profile K, Gentle F ∧ (∀ x, F x ≤ 1) ∧ (∀ x ∈ s, F x = 1) ∧
      ∀ x, 0 < F x → x ∈ U := by
  obtain ⟨q,V,hv,hi,hp⟩ := basis_nhdsSet hs (hu.mem_nhdsSet.mpr h)
  obtain ⟨F,hf,hb,he,hu⟩ := gentle_urysohnAt q (hs.image (map_continuous _)) hv hi
  exact ⟨_, hf.gentle, hb, fun _ hx ↦ he _ (mem_image_of_mem _ hx), fun _ hx ↦ hp (hu _ hx)⟩

omit [T2Space K] in
theorem gentle_symmetricAt (q : LieQuotient K) {U : Set (TimeGroup q.G)} (hu : U ∈ nhds 1) :
    ∃ F : Profile K, GentleAt q F ∧ F.dual = F ∧ 0 < F.mass ∧
      ∀ x, 0 < F x → TimeGroup.map q.proj x ∈ U := by
  obtain ⟨V,hvu,hv,h1⟩ := mem_nhds_iff.mp hu
  obtain ⟨F,hf,_,he,hv⟩ := gentle_urysohnAt q isCompact_singleton hv
    (singleton_subset_iff.mpr h1)
  have hg := hf.inf hf.dual
  refine ⟨_, hg, by rw [Profile.dual_inf, Profile.dual_dual, inf_comm], ?_,
    fun _ hx ↦ hvu (hv _ (hx.trans_le (min_le_left ..)))⟩
  refine integral_pos_of_integrable_nonneg_nonzero (x := 1) (hg.continuous)
    (Profile.integrable _) (Profile.nonneg _) ?_
  simp [Profile.dual_apply, he 1 (by simp)]

theorem gentle_symmetric {U : Set (TimeGroup K)} (hu : U ∈ nhds 1) :
    ∃ F : Profile K, Gentle F ∧ F.dual = F ∧ 0 < F.mass ∧
      ∀ x, 0 < F x → x ∈ U := by
  obtain ⟨q,V,hv,hi,hp⟩ := basis_nhdsSet (S := {1}) isCompact_singleton
    (show U ∈ _ by simpa)
  obtain ⟨F,hf,he,hb,hu⟩ := gentle_symmetricAt q (hv.mem_nhds (hi (by simp)))
  exact ⟨_, hf.gentle, he, hb, fun _ hx ↦ hp (hu _ hx)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP

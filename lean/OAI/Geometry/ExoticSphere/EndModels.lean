import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import OAI.Geometry.AtlasGluing

/-!
Each of the four disjoint ends is identified with a torus times the punctured complex plane. Filling
in the zero sections gives the compactification.
-/

/-! ## Torus ends -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace EndModels

open AtlasGluing
open Function Set Filter _root_.Topology TopologicalSpace
open scoped Manifold ContDiff

abbrev Torus := Circle × Circle

abbrev Tube := Torus × ℂ

abbrev Line := EuclideanSpace ℝ (Fin 1)

abbrev TangentPlane := Line × Line

abbrev TangentSpace := TangentPlane × ℂ

abbrev TorusCoordinates := ModelProd Line Line

abbrev TubeCoordinates := ModelProd TorusCoordinates ℂ

abbrev torusModel : ModelWithCorners ℝ TangentPlane TorusCoordinates := (𝓡 1).prod (𝓡 1)

abbrev tubeModel : ModelWithCorners ℝ TangentSpace TubeCoordinates := torusModel.prod 𝓘(ℝ, ℂ)

def puncturedTube : Set Tube := {t | t.2 ≠ 0}

/-- Transition functions and conditions for adding four caps in fixed normal coordinates. -/
structure FourEnds (W : Type) [TopologicalSpace W] [ChartedSpace TubeCoordinates W] extends
    DisjointAttachments W (fun _ : Fin 4 => Tube) where
  target_eq_puncturedTube : ∀ i, (attachment i).target = puncturedTube
  /-- The region away from these ends is contained in a compact set. We may cut in W at cap radius 1. -/
  exists_compact_core : ∃ A : Set W, IsCompact A ∧ ∀ x, x ∈ A ∨
    ∃ i, x ∈ (attachment i).source ∧ ‖(attachment i x).2‖ ≤ 1
  /-- The radius stays bounded away from zero near each point of the original space. -/
  radius_locally_bounded_below : ∀ i x, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 x,
    y ∈ (attachment i).source → ε ≤ ‖(attachment i y).2‖
  smooth_attachment (i) : ContMDiffOn tubeModel tubeModel ∞ (attachment i) (attachment i).source ∧
                   ContMDiffOn tubeModel tubeModel ∞ (attachment i).symm (attachment i).target

namespace FourEnds

variable {W : Type} [TopologicalSpace W] [ChartedSpace TubeCoordinates W] (P : FourEnds W)
  [Nonempty W]

def Compactification := P.toDisjointAttachments.Space

instance : TopologicalSpace P.Compactification :=
  inferInstanceAs (TopologicalSpace P.toDisjointAttachments.Space)

instance : ChartedSpace TubeCoordinates P.Compactification :=
  inferInstanceAs (ChartedSpace TubeCoordinates P.toDisjointAttachments.Space)

instance [IsManifold tubeModel ∞ W] : IsManifold tubeModel ∞ P.Compactification :=
  P.toDisjointAttachments.smooth tubeModel P.smooth_attachment |>.manifold

abbrev outer : W → P.Compactification := P.toDisjointAttachments.baseMap

abbrev cap (i : Fin 4) : Tube → P.Compactification := P.toDisjointAttachments.pieceMap i

lemma isOpenEmbedding_outer : IsOpenEmbedding P.outer :=
  P.toDisjointAttachments.isOpenEmbedding_baseMap

lemma isOpenEmbedding_cap (i) : IsOpenEmbedding (P.cap i) :=
  P.toDisjointAttachments.isOpenEmbedding_pieceMap i

/-- Gluing equality on the entire punctured cap. -/
lemma cap_outer_eq {i} {x : Tube} (h : x ∈ puncturedTube) :
    P.cap i x = P.outer ((P.attachment i).symm x) :=
  P.toDisjointAttachments.pieceMap_eq_baseMap.mpr ⟨by rwa [P.target_eq_puncturedTube], rfl⟩

lemma cover (x : P.Compactification) : x ∈ range P.outer ∨ ∃ i, x ∈ range (P.cap i) :=
  P.toDisjointAttachments.covered x

omit [Nonempty W] in
/-- Closed graph criterion from the open-end hypotheses. -/
lemma closed_relation [T2Space W] (i : Fin 4) : IsClosed {p : W × Tube |
    p.1 ∈ (P.attachment i).source ∧ P.attachment i p.1 = p.2} := by

  rw [← isOpen_compl_iff]; apply isOpen_iff_mem_nhds.mpr
  rintro ⟨w, y⟩ h
  change ¬(_ ∧ _) at h
  let e := P.attachment i
  by_cases a : y ∈ (P.attachment i).target
  · have k : w ≠ e.symm y := by
      rintro rfl; exact h ⟨e.mapsTo_symm a, e.right_inv a⟩
    have hg : ∀ᶠ p : W × Tube in 𝓝 (w, y), p.1 ≠ e.symm p.2 :=
      (@ContinuousAt.ne_iff_eventually_ne _ _ _ _ _ (w, y) Prod.fst (e.symm ∘ Prod.snd)
        continuous_fst.continuousAt ((e.symm.continuousAt a).comp continuous_snd.continuousAt)).mp k
    filter_upwards [hg] with p hp
    rintro ⟨hs, he⟩
    apply hp
    rw [← he]; exact (e.left_inv hs).symm
  · obtain ⟨ε, hpos, hv⟩ := P.radius_locally_bounded_below i w
    rw [P.target_eq_puncturedTube] at a; change ¬ y.2 ≠ 0 at a
    have ht : ∀ᶠ p : W × Tube in 𝓝 (w, y), ‖p.2.2‖ < ε :=
      Tendsto.eventually (continuous_norm.continuousAt.comp (continuous_snd.continuousAt.comp
        continuous_snd.continuousAt)) (gt_mem_nhds (show ‖y.2‖ < ε by rwa [not_not.mp a, norm_zero]))
    filter_upwards [ht, continuous_fst.continuousAt hv] with p hp he
    rintro ⟨hu, hx⟩; rw [← hx] at hp; exact lt_irrefl ε ((he hu).trans_lt hp)

instance [T2Space W] : T2Space P.Compactification :=
  P.toDisjointAttachments.hausdorff P.closed_relation

instance [SecondCountableTopology W] : SecondCountableTopology P.Compactification :=
  inferInstanceAs (SecondCountableTopology P.toDisjointAttachments.Space)

lemma isCompact_closed_tube : IsCompact (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1 : Set Tube) :=
  isCompact_univ.prod (isCompact_closedBall ..)

instance : CompactSpace P.Compactification := by
  obtain ⟨A, a, h⟩ := P.exists_compact_core
  let D := (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1 : Set Tube)
  have eq : univ = P.outer '' A ∪ ⋃ i, P.cap i '' D := by
    ext x; simp only [mem_univ, true_iff]
    have ho (r : W) : P.outer r ∈ P.outer '' A ∪ ⋃ i, P.cap i '' D := by
      rcases h r with hw|⟨i,hi,hb⟩
      · exact Or.inl ⟨_, hw, rfl⟩
      · refine Or.inr (mem_iUnion.mpr ⟨i, P.attachment i r, ⟨mem_univ _, ?_⟩, ?_⟩)
        · rwa [Metric.mem_closedBall, dist_zero_right]
        exact (P.toDisjointAttachments.baseMap_eq_pieceMap.mpr ⟨hi, rfl⟩).symm
    rcases P.cover x with ⟨r, rfl⟩|⟨i,y,rfl⟩
    · apply ho
    by_cases he : y.2 = 0
    · refine Or.inr (mem_iUnion.mpr ⟨i, y, ⟨mem_univ _, ?_⟩, rfl⟩)
      simp [he]
    rw [P.cap_outer_eq he]; apply ho
  constructor; rw [eq]
  exact (a.image P.isOpenEmbedding_outer.continuous).union
    (isCompact_iUnion (fun i => isCompact_closed_tube.image (P.isOpenEmbedding_cap i).continuous))

end FourEnds
end EndModels

end

end OAI.Geometry.ExoticSphere

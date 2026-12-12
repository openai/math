import OAI.Geometry.DifferentialTopology.Surgery.FingerReduction
import OAI.Geometry.DifferentialTopology.Surgery.GropeDiskEmbedding
import OAI.Geometry.DifferentialTopology.Surgery.HandleSlides
import OAI.Geometry.DifferentialTopology.Surgery.PuncturedManifold
import OAI.Geometry.DifferentialTopology.Surgery.WhitneyReduction
import OAI.Geometry.ExoticSphere.FirstCapChart
import OAI.Geometry.ExoticSphere.HomotopyType

/-!
A handle decomposition yields a Euclidean chart in the punctured four-manifold covering the boundary
sphere of a local ball about the missing point. This gives a homeomorphism of the manifold with the
standard four-sphere.
-/

namespace OAI.Geometry.ExoticSphere

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section
namespace Recognition
open DifferentialTopology DifferentialTopology.Surgery

open ExoticSphere
open CappedManifold

set_option synthInstance.maxSize 8192

abbrev boundarySphere : Set CappedManifold := firstCapChart '' sphere 0 1

lemma fills_low_dimensions : ExtendsThroughDimTwo CappedManifold := by
 obtain ⟨u⟩ := HomotopyType.nonempty_homotopyEquiv_sphere
 change ContinuousMap.HomotopyEquiv CappedManifold (Sphere 5) at u
 exact ⟨ExtendsSpheres.of_homotopyEquiv _ u (fill_sphere (by decide)),
     ExtendsSpheres.of_homotopyEquiv _ u (fill_sphere (by decide)),
    ExtendsSpheres.of_homotopyEquiv _ u (fill_sphere (by decide))⟩

/-- Result on the actual candidate. The selected `SmoothRetract` matches the given atlas. -/
lemma exists_morse_cap :
 ∃ _g : SmoothRetract CappedManifold, (∀ z : CappedManifold,
     (manifoldChart Manifold.TorusModel.I₄ z).IsSmooth) ∧
   ∃ f a b c, SphereLevelData f a b c ∧ c 0 = firstCapChart 0 ∧ Disjoint boundarySphere
     (range c) := by
 have := _root_.OAI.Geometry.Manifold.TorusModel.boundaryless_I₄
 obtain ⟨g, m, n⟩ := smoothRetract_of_manifold Manifold.TorusModel.I₄ (X := CappedManifold)
 have h : HasDimension CappedManifold 4 := by
    exact fun z => (m z).trans _root_.OAI.Geometry.Manifold.TorusModel.finrank_E₄
 have c : IsClosed boundarySphere :=
    ((isCompact_sphere (0 : Euclidean 4) 1).image isOpenEmbedding_firstCapChart.continuous).isClosed
 have e : firstCapChart 0 ∈ boundarySphereᶜ := by
    rw [boundarySphere, mem_compl_iff, isOpenEmbedding_firstCapChart.injective.mem_set_image]
    simp

 have : Nonempty CappedManifold := ⟨firstCapChart 0⟩
 have : Nontrivial CappedManifold := isOpenEmbedding_firstCapChart.injective.nontrivial
 obtain ⟨f, a, b, r, u, d, w⟩ :=
   exists_sphereLevelData h fills_low_dimensions.1.isPathConnected.isConnected.isPreconnected
     (c.isOpen_compl.mem_nhds e)
 exact ⟨_, n, _, _, _, _, u, d, disjoint_compl_right.mono_right w⟩

end Recognition

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section
namespace Recognition
open DifferentialTopology DifferentialTopology.Surgery

open ExoticSphere
open scoped DifferentialTopology.Surgery.Levels

set_option synthInstance.maxSize 8192

theorem exists_handle_decomposition :
 ∃ _g : SmoothRetract CappedManifold, (∀ z : CappedManifold,
     (manifoldChart Manifold.TorusModel.I₄ z).IsSmooth) ∧
   ∃ f a b c, HasSphereCobordism f a b c ∧ c 0 = firstCapChart 0 ∧ Disjoint boundarySphere
     (range c) :=
 let ⟨a, t, f, _, b, c, h, u, w⟩ := exists_morse_cap
 let ⟨l, n⟩ := h.exists_sphereCobordism fills_low_dimensions
 ⟨a, t, f, l, b, c, n, u, w⟩

end Recognition

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere.Recognition

open ExoticSphere OAI.Topology.PuncturedSphere
open Set _root_.Topology Metric

open DifferentialTopology DifferentialTopology.Surgery in
private theorem homeomorph_sphere_of_handle_decomposition : SphereRecognition :=
  sphereRecognition_of_reductions handle_slides finger_reduction
    (Whitney.whitney_of_gropeDiskEmbedding CommonExterior.gropeDiskEmbedding)

set_option synthInstance.maxSize 8192

open scoped DifferentialTopology.Surgery.Levels

theorem exists_punctured_chart :
    ∃ f : EuclideanSpace ℝ (Fin 4) → puncture (firstCapChart 0), IsOpenEmbedding f ∧
      firstCapChart '' sphere 0 1 ⊆ range (Subtype.val ∘ f) := by
  obtain ⟨g, h, f, a, b, c, n, d, w⟩ := exists_handle_decomposition
  obtain ⟨p, u, v, m, j⟩ := n
  have := m.upper_nonempty
  exact m.exists_euclidean_exterior d w (homeomorph_sphere_of_handle_decomposition j)

theorem nonempty_homeomorph_sphere :
    Nonempty (CappedManifold ≃ₜ Sphere₄) :=
  CappedManifold.homeomorphic_sphere_iff_chart_covers_firstCapSphere.mpr exists_punctured_chart

end OAI.Geometry.ExoticSphere.Recognition

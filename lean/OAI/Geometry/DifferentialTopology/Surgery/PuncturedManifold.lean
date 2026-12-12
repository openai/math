import OAI.Geometry.DifferentialTopology.Surgery.LevelShifts
import OAI.Topology.Schoenflies.OpenCell

/-!
The upper level of the stabilized Morse function is the double of a sublevel. Recognizing this
double as a sphere gives an open Euclidean chart in the punctured manifold.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

open OAI.Topology.Schoenflies.Double

variable {c : Euclidean 4 → X} {f : X → ℝ} {a b : ℝ}
   (h : SphereLevelData f a b c)

def SphereLevelData.upperEmbedding : EuclideanChart X := ⟨c, h.superlevel_chart.embedding⟩

lemma SphereLevelData.exterior_eq : h.upperEmbedding.exterior = Surgery.sublevelSet f b := by
 change (c '' ball 0 1)ᶜ = _
 rw [←h.superlevel_chart.sublevel_eq]
 ext
 simp [Surgery.sublevelSet]

lemma SphereLevelData.boundary_eq : h.upperEmbedding.boundary = levelSet f b := by
 change c '' sphere 0 1 = _
 rw [←h.superlevel_chart.level_eq]
 ext
 simp [levelSet]

variable [CompactSpace X]

lemma SphereLevelData.double_homeomorph_level :
    Nonempty (Gluing h.upperEmbedding.collar (levelSet (stabilize f) b)) := by
 have v := pushout_graphs h.morse.cont b
 have : CompactSpace (Surgery.sublevelSet f b) :=
   isCompact_iff_compactSpace.mp (compactSublevels_of_compact h.morse.cont b)
 let p := Homeomorph.setCongr h.exterior_eq
 refine ⟨⟨upperGraph f b ∘ p, Surgery.lowerGraph f b ∘ p, v.left_inj.isClosedEmbedding.comp
       p.isClosedEmbedding,
    v.right_inj.isClosedEmbedding.comp p.isClosedEmbedding, ?_, ?_⟩⟩
 · intro x y
   rw [comp_apply, comp_apply, v.intersection, h.upperEmbedding.collar_boundary, h.boundary_eq]
   constructor
   · rintro ⟨z, g, i⟩
     exact ⟨p.injective (g.symm.trans i),
       show x.val ∈ levelSet f b from (Subtype.ext_iff.mp g : z.val = x.val) ▸ z.prop⟩
   rintro ⟨rfl, m⟩
   exact ⟨⟨_, m⟩, Subtype.ext rfl, Subtype.ext rfl⟩
 · rw [range_comp, range_comp, p.surjective.range_eq, image_univ, image_univ]
   exact eq_univ_of_forall v.cover

include h in

/-- Sphere recognition gives an open Euclidean chart covering the exterior of the cut. -/
lemma SphereLevelData.exists_euclidean_exterior {p : X} (q : c 0 = p) {J : Set X}
    (away : Disjoint J (range c))
   (r : Nonempty (↥(levelSet (stabilize f) b) ≃ₜ Sphere 5)) :
 ∃ g : Euclidean 4 → ↥({p}ᶜ : Set X), IsOpenEmbedding g ∧ J ⊆ range (Subtype.val ∘ g) := by
 subst p
 obtain ⟨e⟩ := h.double_homeomorph_level
 have : CompactSpace (h.upperEmbedding.exterior : Type) :=
     isCompact_iff_compactSpace.mp h.upperEmbedding.isClosed_exterior.isCompact
 obtain ⟨u⟩ := interior_homeomorphic_euclidean e r
 let d : Euclidean 4 → ↥({c 0}ᶜ : Set X) := fun y =>
    ⟨(u.symm y).val.val, (h.upperEmbedding.inclusion (u.symm y).val).prop⟩
 refine ⟨d, .of_comp _
   isOpen_compl_singleton.isOpenEmbedding_subtypeVal
   (h.upperEmbedding.isOpenEmbedding_interior.comp u.symm.isOpenEmbedding), ?_⟩
 intro x m
 let y : h.upperEmbedding.exterior := ⟨x, fun z => away.le_bot ⟨m, image_subset_range _ _ z⟩⟩
 have l : y ∈ h.upperEmbedding.collar.boundaryᶜ := by
    rw [h.upperEmbedding.collar_boundary]
    exact fun z => away.le_bot ⟨m, image_subset_range _ _ z⟩
 refine ⟨u ⟨y, l⟩, ?_⟩
 simp [d, y]

end

end OAI.Geometry.DifferentialTopology.Surgery

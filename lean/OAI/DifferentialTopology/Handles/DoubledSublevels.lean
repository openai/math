module

public import OAI.GeometricTopology.Schoenflies.ChartExterior
public import OAI.DifferentialTopology.Handles.SublevelBoundary

/-! Exterior charts for sublevel sets obtained by removing the interior of a cap. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

open GeometricTopology.Schoenflies

variable {c : euclidean 4 → X} {f : X → ℝ} {a b : ℝ}
   (h : PuncturedSublevel f a b c)

def PuncturedSublevel.puncture : EuclideanChart X := ⟨c, h.upperCap.openEmbedding⟩

lemma PuncturedSublevel.exterior_eq : h.puncture.exterior = Handles.sublevelSet f b := by
 change (c '' ball 0 1)ᶜ = _
 rw [←h.upperCap.sublevelImage]
 ext
 simp [Handles.sublevelSet]

lemma PuncturedSublevel.boundarySphere_eq : h.puncture.boundarySphere = levelSet f b := by
 change c '' sphere 0 1 = _
 rw [←h.upperCap.levelImage]
 ext
 simp [levelSet]

variable [CompactSpace X]

lemma PuncturedSublevel.double :
    Nonempty (Double h.puncture.collar (levelSet (quadraticLift f) b)) := by
 have v := level_is_double h.morsePresentation.cont b
 have : CompactSpace (Handles.sublevelSet f b) := isCompact_iff_compactSpace.mp (exists_sublevel_chart h.morsePresentation.cont b)
 let p := Homeomorph.setCongr h.exterior_eq
 refine ⟨⟨upperGraph f b ∘ p, Handles.lowerGraph f b ∘ p, v.leftInjection.isClosedEmbedding.comp p.isClosedEmbedding,
    v.rightInjection.isClosedEmbedding.comp p.isClosedEmbedding,?_,?_⟩⟩
 · intro x y
   rw [comp_apply, comp_apply, v.intersection, h.puncture.collar_boundary, h.boundarySphere_eq]
   constructor
   · rintro ⟨z, g, i⟩
     exact ⟨p.injective (g.symm.trans i),
       show x.val ∈ levelSet f b from (Subtype.ext_iff.mp g : z.val = x.val) ▸ z.prop⟩
   rintro ⟨rfl, m⟩
   exact ⟨⟨_, m⟩, Subtype.ext rfl, Subtype.ext rfl⟩
 · rw [range_comp, range_comp, p.surjective.range_eq, image_univ, image_univ]
   exact eq_univ_of_forall v.cover

include h in
/-- A topological exterior chart when the upper level is a sphere. -/
lemma PuncturedSublevel.wall {p : X} (q : c 0 = p) {J : Set X} (away : Disjoint J (range c))
   (r : Nonempty (↥(levelSet (quadraticLift f) b) ≃ₜ unitEuclideanSphere 5)) :
 ∃ g : euclidean 4 → ↥({p}ᶜ : Set X), IsOpenEmbedding g ∧ J ⊆ range (Subtype.val ∘ g) := by
 subst p
 obtain ⟨e⟩ := h.double
 have : CompactSpace (h.puncture.exterior : Type) :=
     isCompact_iff_compactSpace.mp h.puncture.isClosed_exterior.isCompact
 obtain ⟨u⟩ := interior_homeomorphic_of_double e r
 let d : euclidean 4 → ↥({c 0}ᶜ : Set X) := fun y =>
    ⟨(u.symm y).val.val, (h.puncture.toPuncture (u.symm y).val).prop⟩
 refine ⟨d,.of_comp _
   isOpen_compl_singleton.isOpenEmbedding_subtypeVal
   (h.puncture.interior_openEmbedding.comp u.symm.isOpenEmbedding),?_⟩
 intro x m
 let y : h.puncture.exterior := ⟨x, fun z => away.le_bot ⟨m, image_subset_range _ _ z⟩⟩
 have l : y ∈ h.puncture.collar.boundaryᶜ := by
    rw [h.puncture.collar_boundary]
    exact fun z => away.le_bot ⟨m, image_subset_range _ _ z⟩
 refine ⟨u ⟨y, l⟩,?_⟩
 simp [d, y]

/-- Existence of auxiliary disks satisfying the smooth sublevel conditions. -/
def admissibleAuxiliaryDisks := ∀ {X : Type} [TopologicalSpace X] [SmoothRetract X] [CompactSpace X],
    TwoConnected X → ∀ {f : X → ℝ} {a b : ℝ} {c : euclidean 4 → X}, PuncturedSublevel f a b c →
    Nonempty (↥(levelSet (quadraticLift f) b) ≃ₜ unitEuclideanSphere 5)

end DifferentialTopology.Handles

end

end

end OAI

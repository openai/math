module

public import OAI.GeometricTopology.TorusInsertion.Openings

namespace OAI

@[expose] public section

/-! The outer and inner boundary charts define a relative identification of the drilled torus. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology.TorusInsertion
open TorusSubdivision
open TorusEmbedding (circleEquiv squareHomeomorph)
open DifferentialTopology
open DifferentialTopology.Handles (HandleSites ScaledDisk TorusFactor puncturedTorus puncturedTorus_subset_chart diskInTorus)
open scoped CircleHomeomorphism

variable {C : HandleSites} (o : C.sites → CircleHomeomorphism)
-- seam mark x : CircleHomeomorphism; ring²
def baseRescaling (p : C.sites) (x : Plane) : Plane :=
   squareHomeomorph (p.val.parametrize (squareHomeomorph.symm (radialExtension (o p).symm x)))

def fiberRescaling (p : C.sites) : OpenSolidTorus → OpenSolidTorus := Prod.map (baseRescaling o p) id

@[simp] lemma cylinder_on (x) : x ∈ interior solid ↔‖x.1‖<1 := by
 unfold solid; rw[interior_prod_eq, interior_closedBall _ (by norm_num)]
 simp

-- for solid teeth, decode in pod
def complexCoordinates: OpenSolidTorus ≃ₜ ℂ×SquareBoundary:=squareHomeomorph.symm.prodCongr
    (Homeomorph.refl _)
lemma baseRescaling_small (p : C.sites) {x : OpenSolidTorus} (u : x ∈ solid) :
    (complexCoordinates (fiberRescaling o p x)).1 ∈ p.val.doubleDisk := by
 change squareHomeomorph.symm (squareHomeomorph _) ∈ _
 rw [squareHomeomorph.symm_apply_apply]
 exact ScaledDisk.parametrize_mem_doubleDisk _ (by simp; exact ((mem_solid x).mp u).trans one_le_two)

def parentReplacement : TorusReplacement C.sites where
    e := fiberRescaling o
    mapsTo_interior p x u := (cylinder_on _).mpr <| by
      convert! C.norm_lt_one_on_doubleDisk p.prop (baseRescaling_small o p u) using 1
      exact (TorusEmbedding.norm_ameter _).symm
    inj p := ( (squareHomeomorph.injective.comp
       (p.val.injective_parametrize.comp (squareHomeomorph.symm.injective.comp (radialExtension (o p).symm).injective))).prodMap
       injective_id).injOn
    cont p := Continuous.continuousOn (by unfold fiberRescaling baseRescaling; fun_prop)
    disjoint_images := by
      intro p t n; rw[onFun, disjoint_left]
      rintro _ ⟨x, u, rfl⟩ ⟨y, v, g⟩
      exact n (Subtype.ext (C.doubleDisk_eq p.prop t.prop
         (baseRescaling_small o p u) (g ▸ baseRescaling_small o t v)))

lemma skim_solid : complexCoordinates '' solid = DifferentialTopology.Handles.closedUnitDisk ×ˢ
    (univ : Set SquareBoundary) := by
 apply complexCoordinates.surjective.preimage_injective
 rw[preimage_image_eq _ complexCoordinates.injective]
 ext x; rw[mem_solid, mem_preimage, mem_prod, and_iff_left (mem_univ _), DifferentialTopology.Handles.mem_closedUnitDisk_iff]
 exact (iff_of_eq (by rw [show ‖(complexCoordinates x).1‖=‖x.1‖ from TorusEmbedding.norm_ameter ..]))

lemma skim_punc (p : C.sites) :
   complexCoordinates '' interiorImage (fiberRescaling o p) = (p.val.parametrize '' ball 0 1) ×ˢ univ := by
 apply Subset.antisymm
 · rintro _ ⟨_, ⟨x, u, rfl⟩, rfl⟩
   refine ⟨?_, trivial⟩
   change squareHomeomorph.symm (squareHomeomorph _) ∈ _
   rw [squareHomeomorph.symm_apply_apply]
   exact ⟨_, mem_ball_zero_iff.mpr (by simp; exact (cylinder_on x).mp u), rfl⟩
 rintro ⟨_, z⟩ ⟨⟨x, v, rfl⟩, _⟩
 refine ⟨_, ⟨(radialExtension (o p) (squareHomeomorph x), z),
   (cylinder_on _).mpr (by dsimp only; rw[norm_radialExtension, TorusEmbedding.norm_meter]; exact mem_ball_zero_iff.mp v), rfl⟩, Prod.ext ?_ rfl⟩
 change squareHomeomorph.symm (baseRescaling _ _ _) = _
 unfold baseRescaling
 rw[squareHomeomorph.symm_apply_apply, ← radialExtension_symm, (radialExtension (o p)).symm_apply_apply,
     squareHomeomorph.symm_apply_apply]

lemma skim_floor : complexCoordinates ''
    (parentReplacement o).drilledTorus = C.puncturedDisk ×ˢ univ := by
 unfold TorusReplacement.drilledTorus parentReplacement
 rw[image_sdiff complexCoordinates.injective, image_iUnion, skim_solid]
 simp_rw [skim_punc]
 unfold HandleSites.puncturedDisk HandleSites.puncturedPlane HandleSites.remainingPlane
 ext x
 simp

def parentGraph : CompactGraph (parentReplacement o).drilledTorus (outerBoundary C) :=
  have b : MapsTo complexCoordinates (parentReplacement o).drilledTorus (C.puncturedDisk ×ˢ univ) := mapsTo_iff_image_subset.mpr
     (skim_floor o).le
  CompactGraph.ofInjection (parentReplacement o).drilledTorus_compact (baseChart C ∘ complexCoordinates) ((city_cont C).comp complexCoordinates.continuous.continuousOn b)
    (by rw [image_comp, skim_floor, baseChart, prodMap_image_prod, image_id]; rfl)
    ((city_inj C).comp complexCoordinates.injective.injOn b)

def parentBoundary (p : C.sites) (x y : SquareBoundary) : OpenSolidTorus :=
    (parentReplacement o).e p (circlePoint (o p x), y)
def childBoundaryPoint {C : HandleSites} (p : C.sites) (x y : SquareBoundary) :
    boundaryProduct C := (C.planeInclusion (p.val.parametrize (circleEquiv x).val), y)
lemma child_boundary_map (p : C.sites) (x y) : (parentGraph o).rel (parentBoundary o p x y)
    (childBoundaryPoint p x y) := by
 refine ⟨_, (parentReplacement o).mapsTo_drilledTorus p ((mem_boundaryTorus _).mpr (norm_ring _)), rfl, Prod.ext ?_ rfl⟩
 change C.planeInclusion (squareHomeomorph.symm (baseRescaling _ _ _)) = _
 unfold baseRescaling
 rw[squareHomeomorph.symm_apply_apply, radialExtension_circlePoint, (o p).symm_apply_apply]
 rfl

lemma outer_boundary_map (x y) : (parentGraph o).rel (circlePoint x, y)
    (C.planeInclusion (circleEquiv x).val, y) :=
 ⟨_, (parentReplacement o).boundary_subset_drilledTorus ((mem_boundaryTorus _).mpr (norm_ring _)), rfl, rfl⟩

lemma has_gate {p : C.sites} {x : OpenSolidTorus}
    (u : x ∈ (parentReplacement o).drilledTorus) (v : x ∈ solidImage ((parentReplacement o).e p)) :
    ∃ a b, x = parentBoundary o p a b := by
 obtain ⟨y, m, rfl⟩ := v
 let a : SquareBoundary := boundaryEquivSphere.symm ⟨y.1, mem_sphere_zero_iff_norm.mpr
      ((mem_boundaryTorus _).mp (((parentReplacement o).mem_drilledTorus_iff p m).mp u))⟩
 refine ⟨(o p).symm a, y.2,?_⟩
 rw [parentBoundary, (o p).apply_symm_apply]; rfl

lemma has_tab {p : C.sites} {x : boundaryProduct C}
    (u : x ∈ outerBoundary C) (v : x ∈ insertionChart p '' commonRegion) :∃ a b, x = childBoundaryPoint p a b := by
 obtain ⟨g, h, rfl⟩ := v
 obtain ⟨⟨y, k, l⟩, _⟩ := u
 obtain ⟨z, b, rfl, _⟩ := C.exists_circle_coordinates p.prop k.2 h.1 l
 obtain ⟨a, m⟩ := circleEquiv.surjective ⟨z, b⟩
 exact ⟨a, g.2, Prod.ext (l.symm.trans (by rw[childBoundaryPoint, m])) rfl⟩

end GeometricTopology.TorusInsertion

end

end

end OAI

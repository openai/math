module

public import OAI.DifferentialTopology.Handles.AttachingCircle

/-! A surface with handles is equipped with a thickening and a framing along each outgoing circle. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}[TopologicalSpace X][SmoothRetract X]

namespace HandleSites
variable (C : HandleSites)

/-- Chart over the planar part of the surface before embedding. -/
def thickenedBase : complexTwoSpace → C.ambientSurface × ℂ := Prod.map C.planeInclusion id
/-- Exit chart based at a symplectic curve. -/
def outletChart (p : ScaledDisk) (r : TorusFactor) (a : unitCircle → unitCircle) :
    complexTwoSpace → C.ambientSurface × ℂ :=
   Prod.map (C.torusInclusion p) id ∘ r.outletCoordinates ∘ rotateNormal a

variable {p : ScaledDisk} (r : TorusFactor) {a : unitCircle → unitCircle}

lemma thickenedBase_boundaryCircle (v) : C.thickenedBase (circleInPlane v) =
    (C.boundaryCircle v, 0) := rfl
lemma outletChart_on_circle (p) (a) (v) :
    C.outletChart p r a (circleInPlane v) = (C.generatingCircle p r v, 0) := by
 simp only [outletChart, comp_apply, show rotateNormal a (circleInPlane v) = circleInPlane v from rotateNormal_base .., r.outletCoordinates_coordinateCircle]
 rfl

def zeroSection : Set (C.ambientSurface × ℂ) := C.surface ×ˢ {0}
lemma isCompact_zeroSection : IsCompact C.zeroSection := C.isCompact_surface.prod isCompact_singleton
lemma thickenedBase_diffeoOn : DiffeoOn C.thickenedBase (zeroSlice C.puncturedDisk) :=
 ((C.diffeoOn_planeInclusion.mono C.puncturedDisk_subset_chart).prodMap (DiffeoOn.id _))

lemma thickenedBase_maps : MapsTo C.thickenedBase (zeroSlice C.puncturedDisk) C.zeroSection := fun _ i => ⟨C.plane_mem_surface i.1, i.2⟩
lemma thickenedBase_mapsTo_zeroSection : MapsTo C.thickenedBase attachingCircle C.zeroSection :=
    C.thickenedBase_maps.mono_left
   (zeroSlice_unitCircleSet ▸ zeroSlice_mono C.unitCircle_subset_puncturedDisk)

lemma diffeoOn_thickenedBase_attachingCircle : DiffeoOn C.thickenedBase attachingCircle :=
    C.thickenedBase_diffeoOn.mono (zeroSlice_unitCircleSet ▸ zeroSlice_mono C.unitCircle_subset_puncturedDisk)
lemma outletChart_diffeoOn (i : p ∈ C.sites) (s :∀ x, SmoothAt a x) :
   DiffeoOn (C.outletChart p r a) attachingCircle := by
 constructor
 · rintro _ ⟨v, rfl⟩
   exact ((localDiffeoAt_rotateNormal s (z := circleInPlane v) (unitSphere.ne _)).join
         ((rotateNormal_base a v).symm ▸ r.localDiffeoAt_outletCoordinates v)).join <|
     LocalDiffeoAt.prodMap ((C.diffeoOn_torusInclusion i).localDiffeoAt _ (show (r.outletCoordinates (rotateNormal a (circleInPlane v))).1 ∈ torusChartSource by
       rw[show rotateNormal a (circleInPlane v) = circleInPlane v from rotateNormal_base .., r.outletCoordinates_coordinateCircle]
       exact puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes ..)))) ((InverseGerms.identity _).localDiffeoAt)
 rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
 rw[C.outletChart_on_circle, C.outletChart_on_circle] at e
 exact congr_arg _ ((C.generatingCircle_embeddingOn i r).injOn trivial trivial (congr_arg Prod.fst e))

lemma outletChart_maps (i : p ∈ C.sites) : MapsTo
    (C.outletChart p r a) attachingCircle C.zeroSection := by
 rintro _ ⟨x, rfl⟩
 rw[outletChart_on_circle]; exact ⟨(C.axisCircles_subset_interior (C.generatingCircle_axisCircles i r x)).1, rfl⟩

lemma outletChart_base (p) (a) (x : ℂ) :
 C.outletChart p r a (x, 0) = (C.generatingCircle p r (radialDirection x), ↑(r.signedDistance (1-‖x‖))) := by
 simp [outletChart, TorusFactor.outletCoordinates, TorusFactor.coordinateCircle, generatingCircle]

end HandleSites

/-- Outlets indexed by a pair. -/
abbrev HandleSites.Outlet (C : HandleSites) := (↥C.sites) × TorusFactor

/-- A disk with handles and a framed tubular neighborhood along its zero section. -/
structure FramedSurface where
  sites : HandleSites
  chart : sites.ambientSurface × ℂ → complexTwoSpace
  diffeoOn : DiffeoOn chart sites.zeroSection
  boundaryFraming : HasNullFrameLoop (chart ∘ sites.thickenedBase)
  twists : ScaledDisk → TorusFactor → unitCircle → unitCircle
  smoothTwists : ∀ p ∈ sites.sites,∀ r x, SmoothAt (twists p r) x
  outletFraming : ∀ p ∈ sites.sites,∀ r, HasNullFrameLoop (chart ∘ sites.outletChart p r (twists p r))

namespace FramedSurface
variable (t : FramedSurface)

abbrev Outlet := t.sites.Outlet

def attachingBoundary : FramedCircle :=
    ⟨_, t.sites.diffeoOn_thickenedBase_attachingCircle.join t.diffeoOn t.sites.thickenedBase_mapsTo_zeroSection, t.boundaryFraming⟩
def outletRotation (i : t.Outlet) : unitCircle → unitCircle := t.twists i.1 i.2
def outgoingBoundary (i : t.Outlet) : FramedCircle :=
  ⟨_, (t.sites.outletChart_diffeoOn _ i.1.prop (t.smoothTwists _ i.1.prop i.2)).join
     t.diffeoOn (t.sites.outletChart_maps _ i.1.prop), t.outletFraming _ i.1.prop i.2⟩

lemma attachingBoundary_eq : t.attachingBoundary.chart = t.chart ∘ t.sites.thickenedBase := rfl
lemma outgoingBoundary_eq (i : t.Outlet) :
    (t.outgoingBoundary i).chart = t.chart ∘ t.sites.outletChart i.1 i.2 (t.outletRotation i) := rfl

def parametrization (x : t.sites.ambientSurface) : complexTwoSpace := t.chart (x, 0)
def image : Set complexTwoSpace := t.parametrization '' t.sites.surface
def interiorImage := t.image \ t.attachingBoundary.support

lemma image_eq : t.image = t.chart '' t.sites.zeroSection := by
 ext
 refine ⟨?_,?_⟩
 · rintro ⟨x, i, rfl⟩; exact ⟨(x, 0), ⟨i, rfl⟩, rfl⟩
 rintro ⟨⟨_, _⟩, ⟨i, rfl⟩, rfl⟩; exact ⟨_, i, rfl⟩

lemma embeddingOn_parametrization : EmbeddingOn t.parametrization t.sites.surface := by
 have m : EmbeddingOn (fun x => (x, (0 : ℂ))) t.sites.surface :=
   ⟨fun x _ => (show LeftInverseGerm _ Prod.fst x from ⟨by fun_prop, by fun_prop, Eventually.of_forall fun _ => rfl⟩).immersionAt,
     fun _ _ _ _ e => congr_arg Prod.fst e⟩
 exact m.join t.diffeoOn.embeddingOn (fun _ i => ⟨i, rfl⟩)

lemma continuousOn_parametrization : ContinuousOn t.parametrization t.sites.surface :=
    t.embeddingOn_parametrization.cont
lemma isCompact_image : IsCompact t.image :=
    t.sites.isCompact_surface.image_of_continuousOn t.continuousOn_parametrization
lemma mapsTo_image : MapsTo t.parametrization t.sites.surface t.image := fun _ w => mem_image_of_mem _ w

lemma circle_attachingBoundary :
    t.attachingBoundary.circle = t.parametrization ∘ t.sites.boundaryCircle := rfl
lemma circle_outgoingBoundary (i : t.Outlet) :
    (t.outgoingBoundary i).circle = t.parametrization ∘ t.sites.generatingCircle i.1 i.2 :=
 funext fun _ => congrArg t.chart (t.sites.outletChart_on_circle ..)

lemma attachingBoundary_subset_image : t.attachingBoundary.support ⊆ t.image := by
 rw[image_eq, FramedCircle.support, attachingBoundary_eq, image_comp]
 exact image_mono (image_subset_iff.mpr t.sites.thickenedBase_mapsTo_zeroSection)

lemma image_boundary_eq_support :
    t.parametrization '' t.sites.boundary = t.attachingBoundary.support := by
 rw[t.attachingBoundary.image_eq_range_circle, circle_attachingBoundary, range_comp]
 simp only [HandleSites.boundary, HandleSites.boundaryCircle, restrictedFamily, range_comp, Subtype.range_val]
 rfl

lemma interiorImage_eq_image : t.interiorImage = t.parametrization '' t.sites.interior := by
 change _ \ _ = _ '' (t.sites.surface \ t.sites.boundary)
 rw[←image_boundary_eq_support, t.embeddingOn_parametrization.injOn.image_sdiff_subset t.sites.boundary_subset_surface]
 rfl

lemma outgoingBoundary_subset_interior (i : t.Outlet) :
    (t.outgoingBoundary i).support ⊆ t.interiorImage := by
 rw[interiorImage_eq_image, (t.outgoingBoundary i).image_eq_range_circle, circle_outgoingBoundary, range_comp]
 exact image_mono (range_subset_iff.mpr fun _ => t.sites.axisCircles_subset_interior (t.sites.generatingCircle_axisCircles i.1.prop i.2 _))

lemma image_eq_interior_union_boundary :
    t.image = t.interiorImage ∪ t.attachingBoundary.support :=
    sdiff_union_of_subset t.attachingBoundary_subset_image |>.symm

end FramedSurface

end DifferentialTopology.Handles

end

end

end OAI

module

public import OAI.GeometricTopology.CoreParametrization.Compression
public import OAI.GeometricTopology.AngleCompression.Coordinates
public import OAI.GeometricTopology.CompactGraph.Evaluation

namespace OAI

@[expose] public section

/-!
Changes of meridian and longitude coordinates realize the boundary markings of a torus
replacement.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

open TorusSubdivision TorusCompression
open scoped CircleHomeomorphism

/-- Attaching region with parametrizations of its outer and inner boundary tori. -/
structure AttachingMaps (ι X : Type) where
   boundarySet : Set X
   outerMap : SquareBoundary → SquareBoundary → X
   innerMaps : ι → SquareBoundary → SquareBoundary → X

structure BoundaryMarkings (ι : Type) where
   outerMeridian : CircleHomeomorphism
   outerLongitude : CircleHomeomorphism
   innerMeridian : ι → CircleHomeomorphism
   innerLongitude : ι → CircleHomeomorphism

def identityMarkings (ι) : BoundaryMarkings ι :=
    ⟨Homeomorph.refl _, Homeomorph.refl _, fun _ => Homeomorph.refl _, fun _ => Homeomorph.refl _⟩

variable {ι X : Type} [Finite ι] [TopologicalSpace X]

structure MarkedReplacement (L : AttachingMaps ι X) (C : TorusReplacement ι)
    (m : BoundaryMarkings ι) : Prop where
    exists_marked_correspondence : ∃ b : CompactGraph C.drilledTorus L.boundarySet,
      (∀ x y : SquareBoundary, b.rel (circlePoint (m.outerMeridian x), m.outerLongitude y) (L.outerMap x y)) ∧
      ∀ i x y, b.rel (C.e i (circlePoint (m.innerMeridian i x), m.innerLongitude i y)) (L.innerMaps i x y)

abbrev ExactReplacement (L : AttachingMaps ι X) (C : TorusReplacement ι) : Prop :=
    MarkedReplacement L C (identityMarkings _)
def AdmitsTilt (L : AttachingMaps ι X) : Prop :=∀ a b : ℝ, a<b → b<a+1 → ∀ ε>0, ∃ C :
    TorusReplacement ι,
   ExactReplacement L C ∧ ∀ i, AngularControl a b ε (C.restrictedTori.charts i) ∨ AngularControl b (a+1) ε (C.restrictedTori.charts i)

/-- Model supply. Perfect if this is a pivot/stop tile. -/
structure TiltData (L : AttachingMaps ι X) (b : Prop) : Prop where
  exists_exactReplacement : ∃ C, ExactReplacement L C ∧ (b → HasPlugs C.restrictedTori)
  tilt : b → AdmitsTilt L

namespace TorusReplacement

/-- A condition sufficient for tilting. -/
def HasEdgeAngles (C : TorusReplacement ι) : Prop := ∀ i,
   (∀ x ∈ solid, LowerEdgeAngle x.2 (C.e i x).2) ∨
     (∀ x ∈ solid, UpperEdgeAngle x.2 (C.e i x).2)

-- ambient and individual coordinate changes
structure CoordinateChanges (ι : Type) where
  outer : OpenSolidTorus ≃ₜ OpenSolidTorus
  innerChange : ι→OpenSolidTorus≃ₜ OpenSolidTorus
  outer_image_solid : outer '' solid = solid
  innerChange_image_solid (i) : innerChange i '' solid = solid
  innerChange_image_inner (i) : innerChange i '' inner = inner

variable (C : TorusReplacement ι) (v : CoordinateChanges ι)

def changeCoordinates : TorusReplacement ι where
  e i := v.outer ∘ C.e i ∘ v.innerChange i
  mapsTo_interior i := mapsTo_iff_image_subset.mpr (by
    rw[image_comp, image_comp, v.innerChange_image_solid]
    exact (image_mono (mapsTo_iff_image_subset.mp (C.mapsTo_interior _))).trans (by rw [v.outer.image_interior, v.outer_image_solid]))
  inj i := v.outer.injective.injOn.comp
    ((C.inj i).comp (v.innerChange i).injective.injOn (mapsTo_iff_image_subset.mpr (v.innerChange_image_solid _).le))
    (mapsTo_image ..)
  cont i := v.outer.continuous.comp_continuousOn ((C.cont i).comp (v.innerChange i).continuous.continuousOn
     (mapsTo_iff_image_subset.mpr (v.innerChange_image_solid _).le))
  disjoint_images := by
    intro i j n
    dsimp only [onFun]
    simp_rw [Set.image_comp, v.innerChange_image_solid]
    exact disjoint_image_of_injective v.outer.injective (C.disjoint_images n)

omit [Finite ι] in
lemma changeCoordinates_punc (i) : interiorImage
    ((C.changeCoordinates v).e i) = v.outer '' interiorImage (C.e i) := by
 unfold interiorImage changeCoordinates
 rw[image_comp, image_comp, (v.innerChange i).image_interior, v.innerChange_image_solid]

omit [Finite ι] in
lemma changeCoordinates_drilledTorus : v.outer '' C.drilledTorus =
    (C.changeCoordinates v).drilledTorus := by
 unfold TorusReplacement.drilledTorus
 rw [image_sdiff v.outer.injective, image_iUnion, v.outer_image_solid]
 simp_rw [changeCoordinates_punc]

omit [Finite ι] in
lemma changeCoordinates_stop (h :∀ i, Nonempty (CoreParametrization (C.e i))) : HasPlugs
    (C.changeCoordinates v).restrictedTori := by
 intro i
 have p : MapsTo v.outer (interior solid) (interior solid) := mapsTo_iff_image_subset.mpr
       (by rw[v.outer.image_interior, v.outer_image_solid])
 obtain ⟨w⟩ : Nonempty (CoreParametrization (v.outer ∘ C.e i)) := (h i).some.of_postcomposition
     v.outer.continuous.continuousOn p v.outer.injective.injOn (fun _ _ => rfl)
 exact w.exists_plugTemplate (by rw [solidImage_restricted]; unfold changeCoordinates; rw [image_comp, image_comp, v.innerChange_image_inner, image_comp])

end TorusReplacement

namespace MarkedReplacement

variable {L : AttachingMaps ι X} {C : TorusReplacement ι} {m : BoundaryMarkings ι}

/-- Coordinate changes absorbing the markings. -/
structure RealizesMarkings (v : TorusReplacement.CoordinateChanges ι) (m : BoundaryMarkings ι) :
    Prop where
 on_outer x y : v.outer (circlePoint (m.outerMeridian x), m.outerLongitude y) = (circlePoint x, y)
 on_inner i x y : v.innerChange i (circlePoint x, y) = (circlePoint (m.innerMeridian i x), m.innerLongitude i y)

omit [Finite ι] in
lemma exact_of_matching_markings (j : MarkedReplacement L C m) {v} (k : RealizesMarkings v m) :
    ExactReplacement L (C.changeCoordinates v) := by
 let t := CompactGraph.ofInjection C.drilledTorus_compact v.outer v.outer.continuous.continuousOn (C.changeCoordinates_drilledTorus v)
      v.outer.injective.injOn
 have turn {x} (h : x ∈ C.drilledTorus) : t.rel x (v.outer x) := CompactGraph.ofInjection_iff.mpr ⟨h, rfl⟩
 obtain ⟨b, e, g⟩ := j.exists_marked_correspondence
 refine ⟨t.symm.trans b, ?_,?_⟩
 · intro x y
   refine ⟨_,?_, e x y⟩
   exact (k.on_outer x y) ▸ turn (b.mem_source (e x y))
 intro i x y
 refine ⟨_,?_, g i x y⟩
 rw [← k.on_inner i x y] -- LHS or..
 exact turn (by rw[k.on_inner]; exact b.mem_source (g i x y))

end MarkedReplacement

/-- Change in plane and fiber. -/
structure FiberedHomeomorphism where
   base: Plane≃ₜPlane
   fiber : Plane → CircleHomeomorphism
   cont : Continuous fiber

namespace FiberedHomeomorphism
def totalHomeomorph (r:FiberedHomeomorphism):OpenSolidTorus≃ₜ OpenSolidTorus where
  toFun x := (r.base x.1, r.fiber x.1 x.2)
  invFun x := (r.base.symm x.1, (r.fiber (r.base.symm x.1)).symm x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by have := r.cont; fun_prop
  continuous_invFun := by have := r.cont; fun_prop
lemma image_prod (r : FiberedHomeomorphism) {A : Set Plane} (h :∀ x, r.base x ∈ A ↔ x ∈ A) :
  r.totalHomeomorph '' (A ×ˢ univ) = A ×ˢ univ := by
 apply r.totalHomeomorph.surjective.preimage_injective
 rw [preimage_image_eq _ r.totalHomeomorph.injective]
 ext x
 exact (and_congr (h _) (iff_of_true (mem_univ _) (mem_univ _))).symm
end FiberedHomeomorphism

def productTwist (x y : CircleHomeomorphism) : FiberedHomeomorphism :=
    ⟨radialExtension x, fun _ => y, continuous_const⟩
lemma productTwist_image_cylinder (x y : CircleHomeomorphism) (d : ℝ) :
   (productTwist x y).totalHomeomorph '' (closedBall 0 d ×ˢ univ) = closedBall 0 d ×ˢ univ :=
 FiberedHomeomorphism.image_prod _ (by simp [productTwist])

def BoundaryMarkings.coordinateChanges (m : BoundaryMarkings ι) :
    TorusReplacement.CoordinateChanges ι where
  outer := (productTwist m.outerMeridian.symm m.outerLongitude.symm).totalHomeomorph
  innerChange i := (productTwist (m.innerMeridian i) (m.innerLongitude i)).totalHomeomorph
  outer_image_solid := productTwist_image_cylinder ..
  innerChange_image_solid _ := productTwist_image_cylinder ..
  innerChange_image_inner _ := productTwist_image_cylinder ..

omit [Finite ι] in
lemma BoundaryMarkings.realizesMarkings (m : BoundaryMarkings ι) :
    MarkedReplacement.RealizesMarkings m.coordinateChanges m := by
 constructor
 · intro x y
   change (radialExtension _ _, m.outerLongitude.symm _) = _
   rw [radialExtension_circlePoint, m.outerMeridian.symm_apply_apply, m.outerLongitude.symm_apply_apply]
 · intro i x y
   exact Prod.ext (radialExtension_circlePoint _ _) rfl

end GeometricTopology

end

end

end OAI

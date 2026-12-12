import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.ExoticSphere.PageResolution.MulticurveLabels

/-!
The generating layers on a pair of pants carry bounds on morphism degrees.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Filter _root_.Topology
open Skein.EnhancedSewing Skein.FramedCurve
open Pages.PlanarCurves Manifold.PlanarMulticurve

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG AnnularWords

abbrev pantsWire := PhasedTangle (nil .bare (slab 2))

/-- A generating lower deck, closed under stacking. -/
structure GeneratingFamily (R : PhasedCategories) (b : CylinderOps) where
  member : pantsWire → Prop
  vac : member emptyTangle
  generates : (SurfaceCategory R .bare (page 2)).Generates (Subtype.val : {x // member x} → _)
  low {x y : pantsWire} : member x → member y → ∀ {d} (u : (SurfaceCategory R .bare (page 2)).cohomology x y),
    Morita.Homogeneous d u → u ≠ 0 → d.1 ≤ 0
  isomorphic {x y : pantsWire} :
    (SurfaceCategory R .bare (page 2)).Isomorphic x y → member x → member y
  stack {x y : pantsWire} :
    member x → member y → member ((stackingOperation b (page 2) .bare).obj x y)
  place (f : Manifold.Collars.OrientedEmbedding (page 2) (page 2)) :
    Surjective f.f → ∀ {x}, member x →
      member ((R.emptyBoundaryOps.one .bare (slab 2) (slab 2) f.onCylinder).obj x)

end PageResolution

end

end OAI.Geometry.ExoticSphere

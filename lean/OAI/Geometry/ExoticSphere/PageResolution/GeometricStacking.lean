import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.ExoticSphere.Annulus.BandDuality
import OAI.Geometry.ExoticSphere.PageResolution.MulticurveLabels

/-!
Transport and the slab adjunction act on the page category.
-/

/-! Transport & slab adjunction on pages. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Filter _root_.Topology
open Skein.EnhancedSewing Skein.FramedCurve
open Pages.PlanarCurves Manifold.PlanarMulticurve
open AnnularWords

variable {n : ℕ} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}

/-- Actual-level comparisons on page powers. -/
structure GeometricStacking (R : PhasedCategories) (b : CylinderOps) (n : ℕ) : Prop where
  stackingRules : Annulus.BandDuality.DualityLaws R b
  back (i : MulticurveLabel n) :
    (SurfaceCategory R .lifted (page n)).Isomorphic (Annulus.BandDuality.dualLabel b (generatorWire i)) (generatorWire i)
  place (f : Manifold.Collars.OrientedEmbedding (page n) (page n)) :
    Surjective f.f → ∀ i : MulticurveLabel n, ∃ j : MulticurveLabel n, j.multiplicities = mapMultiplicity (planeOf f.f) i.multiplicities ∧
      (SurfaceCategory R .lifted (page n)).Isomorphic
        ((R.emptyBoundaryOps.one .lifted (slab n) (slab n) f.onCylinder).obj (generatorWire i))
        (generatorWire j)

variable {b : CylinderOps}

variable (H)

/-- Transfer of stack Hom. -/
lemma GeometricStacking.adj (w : GeometricStacking R b n) (i j k : MulticurveLabel n) :
    Annulus.BandDuality.CohomologyEquiv ((pageCategory H R n).homComplex (stack H R b i j)
        (generator H R k))
      ((pageCategory H R n).homComplex (generator H R j) (stack H R b i k)) := by
  have e (x y : PhasedTangle (phasedPage n)) :
      Annulus.BandDuality.CohomologyEquiv ((SurfaceCategory R .lifted (page n)).homComplex x y)
        ((pageCategory H R n).homComplex (liftWire H R x) (liftWire H R y)) :=
    ⟨_, (pageHull H R n).fullyFaithful x y⟩
  exact ((e ..).symm.trans (w.stackingRules.adj (w.back i) _ _)).trans (e ..)

variable {H}

lemma GeometricStacking.adjoint_bound (w : GeometricStacking R b n) (i j k : MulticurveLabel n) :
    (pageCategory H R n).NonnegativeHoms (stack H R b i k) (generator H R j) →
    (pageCategory H R n).NonnegativeHoms (generator H R k) (stack H R b i j) := by
  rintro ⟨a, c⟩
  obtain ⟨_, h⟩ := (w.adj H i k j).symm
  obtain ⟨_, g⟩ := w.adj H i j k
  exact ⟨a.of_inj h.1, c.of_inj g.1⟩

end PageResolution

end

end OAI.Geometry.ExoticSphere

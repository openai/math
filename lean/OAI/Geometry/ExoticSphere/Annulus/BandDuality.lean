import OAI.Geometry.ExoticSphere.AnnularWords.TensorWords

/-!
We state the duality relations for band labels in terms of invertible cohomology classes.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.BandDuality
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Function Skein.EnhancedSewing AnnularWords

/-- There is a graded isomorphism on H. -/
def CohomologyEquiv (A B : Cochain) : Prop :=
  ∃ f : Morita.CohomologyMap A B, Bijective f

lemma CohomologyEquiv.symm {A B} (m : CohomologyEquiv A B) : CohomologyEquiv B A :=
  let ⟨f, b⟩ := m
  ⟨_, f.inv_bijective b⟩

lemma CohomologyEquiv.trans {A B C} (m : CohomologyEquiv A B) (n : CohomologyEquiv B C) :
    CohomologyEquiv A C :=
  let ⟨f, b⟩ := m
  let ⟨g, c⟩ := n
  ⟨g.comp f, c.comp b⟩

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

abbrev BandLabel (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) :=
  PhasedTangle (nil h Y.cylinder)

abbrev dualLabel (b : CylinderOps) (x : BandLabel h Y) : BandLabel h Y :=
  b.bar (p := 0) (q := 0) x

abbrev composeLabels (b : CylinderOps) (x y : BandLabel h Y) : BandLabel h Y :=
  (stackingOperation b Y h).obj x y

/-- A point of the band pairing which exhibits the duality in both arguments. -/
structure InvertibleClass (R : PhasedCategories) (b : CylinderOps) (x y : BandLabel h Y)
    (u : (SurfaceCategory R h Y).cohomology emptyTangle (composeLabels b x y)) : Prop where
  gr : Morita.Homogeneous 0 u
  left (z) : Bijective (fun f : (SurfaceCategory R h Y).cohomology x z =>
    (R.binaryOp (stackingOperation b Y h)).mapCohomology₂ f ((SurfaceCategory R h Y).one y) ⋄ u)
  right (z) : Bijective (fun f : (SurfaceCategory R h Y).cohomology y z =>
    (R.binaryOp (stackingOperation b Y h)).mapCohomology₂ ((SurfaceCategory R h Y).one x) f ⋄ u)

structure DualityLaws (R : PhasedCategories) (b : CylinderOps) : Prop where
  unit_l {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (x : BandLabel h Y) :
    (SurfaceCategory R h Y).Isomorphic (composeLabels b emptyTangle x) x
  unit_r {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (x : BandLabel h Y) :
    (SurfaceCategory R h Y).Isomorphic (composeLabels b x emptyTangle) x
  assoc {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (x y z : BandLabel h Y) :
    (SurfaceCategory R h Y).Isomorphic (composeLabels b (composeLabels b x y) z) (composeLabels b x (composeLabels b y z))
  invertibleClass {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (x y : BandLabel h Y) :
    (SurfaceCategory R h Y).Isomorphic (dualLabel b x) y → ∃ u, InvertibleClass R b x y u
  adj {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {x x' : BandLabel h Y} :
    (SurfaceCategory R h Y).Isomorphic (dualLabel b x) x' → ∀ (y z : BandLabel h Y),
    CohomologyEquiv ((SurfaceCategory R h Y).homComplex (composeLabels b x y) z) ((SurfaceCategory R h Y).homComplex y (composeLabels b x' z))

end Annulus.BandDuality

end

end OAI.Geometry.ExoticSphere

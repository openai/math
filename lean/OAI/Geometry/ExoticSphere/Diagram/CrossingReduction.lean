import OAI.Geometry.ExoticSphere.Diagram.RegionEmbedding
import OAI.Geometry.Skein.ColoredLinks
import OAI.Geometry.Skein.WritheShift

/-!
A signed crossing and its straight and bent resolutions specify the local evaluation relation,
together with a margin for changes of chart.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

abbrev ResolutionRelation :=
  ∀ X : Manifold.Collars.OrientedManifold 3, Bool → Ribbon X.toOpenManifold →
    Ribbon X.toOpenManifold → Ribbon X.toOpenManifold → Prop

/-- Complement has all charges. -/
def AvoidsPrescribedSet {X Y : Manifold.Collars.OrientedManifold 3}
    (f : Manifold.Collars.OrientedEmbedding X Y) :
    Prop :=
  ∀ u, ∃ w, CompactFraming Y.toOpenManifold w ∧ cohomologyClass Y.toOpenManifold w = u ∧
    Disjoint (Skein.TangleCategory.support w) (closure (range f.f))

variable {Y : Manifold.Collars.OrientedManifold 3}
  {S : CategoryTheory.BigradedDG.Morita.BundledCategory}

def SignedCrossing (pos : Bool) (A P B : Skein.ResolutionCube.GradedFamily S) : Prop :=
  if pos then Skein.ResolutionCube.CrossingTriangle A P B else Skein.ResolutionCube.CrossingTriangle
    B P A

/-- Move/shift/curl invariance. -/
structure EvaluationInvariance (Y : Manifold.Collars.OrientedManifold 3)
    (price : Ribbon Y.toOpenManifold → Skein.ResolutionCube.GradedFamily S) :
    Prop where
  hasShift : Nonempty S.Shift
  move {a b} : Ribbon.Isotopic a b → price a = price b
  shift {a x y k d} : x ∈ price a k → S.ShiftedIso x y (AnnularWords.writheShift d) → y ∈ price a (k+2*d)
  curl {a b} : Ribbon.Twist Y.orientation a b (-1) →
    ∀ {k : ℤ} {x y}, S.ShiftedIso x y (0, 1) →
      (x ∈ price a (k + -1) ↔ y ∈ price b k)

def PreservesResolutions (B : ResolutionRelation) (Y : Manifold.Collars.OrientedManifold 3)
    (price : Ribbon Y.toOpenManifold → Skein.ResolutionCube.GradedFamily S) :
    Prop :=
  ∀ (X : Manifold.Collars.OrientedManifold 3) (f : Manifold.Collars.OrientedEmbedding X Y),
    AvoidsPrescribedSet f →
    ∀ {pos a p b}, B X pos a p b →
      SignedCrossing pos (price (a.place f)) (price (p.place f)) (price (b.place f))

structure CrossingReduction (B : ResolutionRelation) : Prop where
  all {Y : Manifold.Collars.OrientedManifold 3} {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {price : Ribbon Y.toOpenManifold → Skein.ResolutionCube.GradedFamily S} :
    EvaluationInvariance Y price → PreservesResolutions B Y price → ∀ {t}, Cut Y.orientation t →
      Skein.ResolutionCube.CrossingTriangle (price (t 0)) (price (t 1)) (price (t 2))

lemma CrossingReduction.mono {A B : ResolutionRelation} (h : CrossingReduction A)
    (k : ∀ ⦃X pos a p b⦄, A X pos a p b → B X pos a p b) :
    CrossingReduction B where
  all g s := h.all g (fun X f hf _ _ _ _ w => s X f hf (k w))

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

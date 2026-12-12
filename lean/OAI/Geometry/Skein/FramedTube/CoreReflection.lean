import OAI.Geometry.Manifold.SolidTorus

/-!
A core reflection reverses the solid torus coordinate while fixing the angular parameter. The
comparison of framed tube charts is by equality of germs.
-/

namespace OAI.Geometry.Skein.FramedTube

open scoped ContDiff _root_.Manifold _root_.Topology Function ExoticSphere.Cap
open Set Function Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein SeparatingCut ExoticSphere.ParallelCore Sector Sector.Region
open AnnularTrace
open OAI.Algebra.BigradedComplex
open Sector.Meridian Sector.Meridian.Arc
open scoped Sector.Meridian Sector.Meridian.Arc
open OAI.Geometry.Skein.ProductCharts (prod tangent_prod)
noncomputable section

open Manifold.SolidTorus

def reflectCore :
    Manifold.SmoothPartialEquiv torusProductModel torusProductModel torusProduct torusProduct :=
  prod (refl (Euclidean 1) Circle) reflectionChart

def ReflectsNearCore {S : Ambient} (T U : FramedTube S.X) (m : PositiveDiffeomorph S) :=
  ∀ z : torusProduct, z.2 ∈ closedTube Tube.radius → m.f ∘
    (Meridian.Arc.standard (S := S) T) =ᶠ[𝓝 z]
    (Meridian.Arc.standard (S := S) U) ∘ reflectCore

end

end OAI.Geometry.Skein.FramedTube

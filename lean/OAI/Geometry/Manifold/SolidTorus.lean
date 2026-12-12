import OAI.Geometry.ExoticSphere.ApertureAlgebra.LegChart
import OAI.Geometry.ExoticSphere.ApertureAlgebra.Rescaling

/-!
Inverting the circle coordinate gives a smooth involution of the open solid torus.
-/

namespace OAI.Geometry.Manifold.SolidTorus

open scoped ContDiff _root_.Manifold _root_.Topology Function ExoticSphere.Cap
open Function Set Filter _root_.Topology OAI.Geometry.Manifold.PartialDiffeomorph
open Skein Skein.SeparatingCut ExoticSphere.ParallelCore Skein.Sector Skein.Sector.Region
open Skein.AnnularTrace
noncomputable section

open Skein.Sector.Meridian Skein.Sector.Meridian.Arc Skein.ProductCharts
open Skein.AnnularTrace.Tube (BoundaryProfile)
open scoped Skein.Sector.Meridian Skein.Sector.Meridian.Arc

def invertCircle : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toFun x := x⁻¹
  invFun x := x⁻¹
  right_inv := inv_inv
  left_inv := inv_inv
  contMDiff_toFun := contMDiff_id.inv
  contMDiff_invFun := contMDiff_id.inv

def reflect : OpenSolidTorus ≃ₘ⟮𝓘(ℝ, SolidTorusModel), 𝓘(ℝ, SolidTorusModel)⟯ OpenSolidTorus where
  toFun x := (x.1⁻¹, x.2)
  invFun x := (x.1⁻¹, x.2)
  right_inv x := Prod.ext (inv_inv _) rfl
  left_inv x := Prod.ext (inv_inv _) rfl
  contMDiff_toFun := by rw [modelWithCornersSelf_prod]; exact (invertCircle.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := by rw [modelWithCornersSelf_prod]; exact (invertCircle.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

abbrev reflectionChart :
    SmoothPartialEquiv SolidTorusModel SolidTorusModel OpenSolidTorus OpenSolidTorus :=
  reflect.toPartialDiffeomorph

end

end OAI.Geometry.Manifold.SolidTorus

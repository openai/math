import OAI.Geometry.Skein.SolidTorus.PolarCoordinates

/-!
Identify the square disk with a round disk by an orientation-preserving change of coordinates.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Holonomy
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology Skein.FramedFamily Decomposition
open Holonomy

open Skein

/-- The standard linear identification. -/
def complexIsometry : ℂ ≃ₗᵢ[ℝ] Skein.Euclidean 2 := Complex.orthonormalBasisOneI.repr

lemma positive_complexIsometry :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.complexOrientation
      (Manifold.Collars.euclidean 2).orientation complexIsometry := by

  have k : Complex.basisOneI.map complexIsometry.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [complexIsometry]
  exact Manifold.Orientation.positive_axis_linear complexIsometry.toContinuousLinearEquiv
    (congrArg Module.Basis.orientation k)

private lemma mem_disk (x : Skein.Euclidean 2) : x ∈ Skein.disk 2 ↔ ‖x‖ < 1 :=
  Metric.mem_ball.trans (by rw [dist_zero_right])

def roundEquiv : VertexCharge.orientedOpenDisk.X ≃ Manifold.Collars.planeDisk.X where
  toFun z := ⟨complexIsometry z.val, (mem_disk _).mpr ((complexIsometry.norm_map _).trans_lt z.property)⟩
  invFun p := ⟨complexIsometry.symm p.val,
    (complexIsometry.symm.norm_map _).trans_lt ((mem_disk _).mp p.property)⟩
  left_inv _ := Subtype.ext (complexIsometry.symm_apply_apply _)
  right_inv _ := Subtype.ext (complexIsometry.apply_symm_apply _)

lemma positive_roundEquiv :
    Manifold.Orientation.PreservesOrientation VertexCharge.orientedOpenDisk.orientation
      Manifold.Collars.planeDisk.orientation roundEquiv := by
  have p :
      Manifold.Orientation.PreservesOrientation Manifold.Collars.planeDisk.orientation
        (Manifold.Collars.euclidean 2).orientation Subtype.val :=
    Manifold.Orientation.positive_pullOrientation ..
  exact p.of_comp_left Subtype.val_injective (VertexCharge.positive_disk.comp
      positive_complexIsometry)

def roundPlace :
    Manifold.Collars.OrientedEmbedding VertexCharge.orientedOpenDisk Manifold.Collars.planeDisk where
  f := roundEquiv
  preservesOrientation := positive_roundEquiv
  inj := roundEquiv.injective

def toRoundDisk : Manifold.Collars.OrientedEmbedding Disk Manifold.Collars.planeDisk :=
  SolidTorus.squareToDisk.comp roundPlace

def ofRoundDisk : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk Disk where
  f := SolidTorus.diskToSquare.f ∘ roundEquiv.symm
  inj := SolidTorus.diskToSquare.inj.comp roundEquiv.symm.injective
  preservesOrientation := (positive_roundEquiv.inverse roundEquiv.left_inv roundEquiv.surjective).comp SolidTorus.diskToSquare.preservesOrientation

lemma toRoundDisk_ofRoundDisk : LeftInverse toRoundDisk.f ofRoundDisk.f :=
  SolidTorus.squareToDisk_diskToSquare.comp roundEquiv.symm.left_inv

lemma ofRoundDisk_toRoundDisk : LeftInverse ofRoundDisk.f toRoundDisk.f :=
  roundEquiv.left_inv.comp SolidTorus.diskToSquare_squareToDisk

end Holonomy

end

end OAI.Geometry.ExoticSphere

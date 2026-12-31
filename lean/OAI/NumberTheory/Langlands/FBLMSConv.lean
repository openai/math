module

public import OAI.NumberTheory.Langlands.FBLMS
public import OAI.NumberTheory.Langlands.LMS.Convolution
public import OAI.NumberTheory.Langlands.SingularAPI
import OAI.NumberTheory.Langlands.BLDisplacement
import OAI.Geometry.Langlands.DisplacementConv
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Convolution for the formal-bundle LMS in the scalar case
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands Geometry.Langlands

universe u
open _root_.MeasureTheory

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]

theorem Row.displacement_point (A : Row (FB C)) (x y : BL A.obj) :
    displacement (A.point x) (A.point y) = ENNReal.ofReal A.dim⁻¹ • displacement x y :=
  displacement_of_scaled_gap (inv_nonneg.mpr A.dim_pos.le) (fun t => by
    rw [← A.point_shift, A.gap_point])

variable (C) in
theorem FB.convolution [BFSingAPI C] [Subsingleton (Eval C)] :
    (system C).Convolution := by
  intro A B
  apply displacement_mul_of_dense ((system C).continuous_mul A B) A.dense_point B.dense_point
  intro x x' y y'
  have : IsFiniteMeasure (ENNReal.ofReal B.dim⁻¹ • displacement y y') :=
    inferInstanceAs (IsFiniteMeasure ((B.dim⁻¹).toNNReal • displacement y y'))
  rw [← A.point_tensor, ← A.point_tensor, Row.displacement_point, A.displacement_point,
    B.displacement_point, Row.dim_mul, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr A.dim_pos.le),
    BL.displacement_tensor, Measure.conv_smul_left,
    Measure.conv_comm (displacement x x') (ENNReal.ofReal B.dim⁻¹ • displacement y y'),
    Measure.conv_smul_left, Measure.conv_comm, smul_smul]

end OAI.NumberTheory.Langlands

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Gm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MProducts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Pigment

/-!
# Chern character

The Chern character from rational cube K of vector bundles,
as a map into M.
The construction is `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.pigment`.
The lemmas `ch_pull` and `ch_mul` show that it respects pullbacks and products.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.VB

variable {X Y : QP ℚ} {d e f : ℤ}

/-- Rational Chern character. -/
noncomputable def ch : K X d →ₗ[ℚ] M (Dia.of X) M.point := by
  exact Character.pigment

theorem ch_kDeg (x : K X d) : (ch x).KDeg d := by
  exact Character.pigment_kDeg x

theorem ch_pull (u : Y ⟶ X) (x : K X d) :
    ch (K.pull u x) = M.of u ≫ᵐ ch x := by
  exact Character.pigment_pull u x

theorem ch_unit (X : QP ℚ) : ch (K.obj (one X)) = M.top X := by
  exact Character.pigment_unit X

theorem ch_mul (h : d + e = f) (x : K X d) (y : K X e) :
    ch (K.mul h x y) = (ch x).cup (ch y) := by
  exact Character.pigment_mul h x y

open scoped BSD.Common.Analytic in
theorem ch_gm_winding :
    ((ch (K.loop gm)).wt 1).eval = -(QP.gmMark archQ).winding ℚ := by
  exact Character.pigment_gm

theorem ps_bool_bq : (QP.ps ℚ Bool).BQ.LE 2 := by
  exact Character.ps_bool_le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB

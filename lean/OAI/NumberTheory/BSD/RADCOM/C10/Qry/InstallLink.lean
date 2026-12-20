module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Install
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Link and variance upon installing pins
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Pins

variable {I J : Type} (R : Pins I) {X : HMat I}

theorem afterLink_eq_self {z : QCol I} (h : R.mat.adj * z = 0) :
    R.afterLink X z = z := by
  rw [afterLink, QMat.mul_assoc _ _ z, h, QMat.mul_zero, add_zero]

variable [Finite I]

theorem afterLink_mat_mul (hx : X.PosDef) (hr : (R.res X).PosDef) (u : QCol I) :
    R.afterLink X (X.mat * u) = (R.after X).mat * u := by
  rw [afterLink, after_eq R hx hr]
  hmat

theorem quad_after (hx : X.PosDef) (hr : (R.res X).PosDef) (u : QCol I) :
    (R.after X).quad u =
      X.quad u + (R.res X)⁻¹.quad (R.mat.adj * (X.mat * u)) := by
  rw [after_eq R hx hr]
  hmat

theorem before_mat_mul_eq (hx : X.PosDef) {u : QCol I}
    (h : R.mat.adj * (X.mat * u) = 0) :
    (R.before X).mat * u = X.mat * u := by
  rw [before_eq R hx]
  hmat [h]


theorem afterLink_map (f : I ↪ J) (Y : HMat J) (z : QCol J) :
    QMat.select f * ((R.map f).afterLink Y z) =
      R.afterLink (Y.select f) (QMat.select f * z) := by
  rw [afterLink, afterLink, res_map]
  rw [show (R.map f).mat = (QMat.select f).adj * R.mat by rfl]
  hmat

end OAI.NumberTheory.BSD.RADCOM.C10.Pins

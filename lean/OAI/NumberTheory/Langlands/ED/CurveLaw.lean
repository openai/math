module

public import OAI.NumberTheory.Langlands.ED.Square
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions

/-! # Geometric input to the abstract tower construction -/

public section

namespace OAI.NumberTheory.Langlands.ED

open _root_.CategoryTheory AG Space QC

variable [Curve] [OriginData]

class CurveLaw : Prop extends CurveSquare where
  proper : Proper (toPt E)
  ample : Ample theta
  sq : Sec.ofHom thetaS = (Sec.ofHom thetaSec).tensor (Sec.ofHom thetaSec)
  theta_zero (A) (x : E A) : thetaSec.app x 1 = 0 ↔ x = 0
  basefree (A) (x : E A) (e : (theta.mul theta).Frame x) :
    IsCoprime (e.coeff (thetaS.app x 1)) (e.coeff (thetaT.app x 1))

  finite (n : ℤ) : Module.Finite K0 (theta.pow n).sheaf.Sec
  dim (n : ℤ) (hn : n ≠ 0) : Module.finrank K0 (theta.pow n).sheaf.Sec ≤ n.toNat
  constants : Function.Surjective (algebraMap K0 (unit E).Sec)

  reduced : Reduced E
  dense (s : Set (E (baseAlg K0))) (h : s.Infinite) : Dense ((fun x => point x ⊥) '' s)
  finite_mul (z : GaussianInt) (hz : z ≠ 0) : FiniteMap (eMul z)
  surj_mul (z : GaussianInt) (hz : z ≠ 0) :
    Function.Surjective (fun x : E (baseAlg K0) => z • x)
  torsion_mul (z : GaussianInt) (hz : z ≠ 0) (hn : ¬ IsUnit z) :
    ∃ x : E (baseAlg K0), x ≠ 0 ∧ z • x = 0

end OAI.NumberTheory.Langlands.ED

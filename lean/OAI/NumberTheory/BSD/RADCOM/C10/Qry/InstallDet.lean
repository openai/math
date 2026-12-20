module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Install
public import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Determinant update for installing pins
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
variable {I : Type} [Finite I]

namespace Pins

variable (R : Pins I) {A : HMat I}

omit [Finite I] in
private lemma swap_schur (A : HMat I) :
    (1 : HMat R.J).schur R.mat.adj A = A - R.mat.cov := by
  unfold HMat.schur
  hmat [(HMat.posDef_one (ι := R.J)).mul_inv]

lemma det_precision_sub (h : A.PosDef) :
    (A - R.mat.cov).det = A.det * (R.res A⁻¹).det := by
  change _ = _ * (A.schur R.mat 1).det
  rw [← HMat.det_block h.isUnit, HMat.det_block' HMat.posDef_one.isUnit, swap_schur]
  simp

lemma detP_precision_sub (A : HMat I) :
    (A - R.mat.cov).detP = A.detP * (R.res A⁻¹).detP := by
  change _ = _ * (A.schur R.mat 1).detP
  rw [← HMat.detP_block, HMat.detP_block', swap_schur]
  simp

end Pins

lemma PinSplit.det_base {P R Q : Pins I} (t : PinSplit P R Q) (h : P.base.PosDef) :
    Q.base.det = P.base.det * (R.res P.floor).det := by
  rw [t.base_eq]
  exact R.det_precision_sub h

end OAI.NumberTheory.BSD.RADCOM.C10

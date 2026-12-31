module

public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.BsRows
public import OAI.NumberTheory.Langlands.Degree.HN2
public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.Section
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope

/-! # HN section on bounded slopes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith) [R.BsClosed] [Compatible R]

def hnFlag (A : Row R.Bs) : R.generic A.asB :=
  A.asB.ofScore A.asB.bdl.degree.hn2

@[simp] theorem toScore_hnFlag (A : Row R.Bs) :
    (A.asB.toScore (R.hnFlag A)).toScore = A.asB.bdl.hn :=
  A.asB.bdl.degree.hn2_eq <|
    (A.asB.bdl.boundedSlopes_iff_bounded.mp A.boundedSlopes_asB).l2

def hnSection : (R.generic.pull R.bs.inclR).Section where
  val A := R.hnFlag A
  act {A B} e := by
    rw [LMS.pull_act]
    apply B.asB.toScore.injective
    apply Score2.ext
    rw [Row.toScore_act, toScore_hnFlag, toScore_hnFlag]
    ext t : 1
    exact Bundle.map_hn_iso _ _ (R.bs.inclR.rowIso e).bdlObj t
  sum {A B} h := by
    rw [LMS.pull_sum, FullSub.inclR_sumIso, LMS.act_refl]
    apply h.sum.asB.toScore.injective
    refine Eq.trans ?_ (Row.toScore_sum (R.bs.inclR.same h) _ _).symm
    apply Score2.ext
    rw [Score2.toScore_prod, toScore_hnFlag, toScore_hnFlag, toScore_hnFlag]
    exact congrArg Score.ge (A.asB.bdl.hn_bip B.asB.bdl)
  mul A B := by
    rw [LMS.pull_mul, FullSub.inclR_mulIso, LMS.act_refl]
    apply (A * B).asB.toScore.injective
    refine Eq.trans ?_ (Row.toScore_mul (R.hnFlag A) (R.hnFlag B)).symm
    apply Score2.ext
    rw [Score2.toScore_tensor, toScore_hnFlag, toScore_hnFlag, toScore_hnFlag]
    exact congrArg Score.ge (A.asB.bdl.hn_tensor B.asB.bdl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

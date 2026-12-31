module

public import OAI.NumberTheory.Langlands.ShadowBase
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.HaveConsole
import OAI.NumberTheory.Langlands.SimpleUnit
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Validity for the base console -/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace ArithmeticIntersections.Arith

variable (R : Arith)

theorem rkNG_aid (X : R.NG) : R.rkNG (aid X) = R.rank (R.ng X) := by
  rw [rkNG,R.ng.map_aid,Length.rk_aid,R.rank_eq_len]

variable [R.NeutralTensor]

theorem faithful_tRightNG {X : R.NG} (h : 0 < R.rkNG (aid X)) :
    (tRight X).Faithful := by
  rw [R.rkNG_aid] at h
  intro _ _ _ _ he
  exact R.faithful_ng (faithful_tRight (mt R.rank_eq_zero.mpr h.ne') he)

theorem scalarNG_one (X : R.NG) : R.scalarNG 1 X = aid X := by
  rw [scalarNG,map_one,Mor.one_def,tScalar_aid]

theorem scalarNG_add (a b : R.k) (X : R.NG) :
    R.scalarNG (a + b) X = R.scalarNG a X + R.scalarNG b X := by
  unfold scalarNG
  rw [map_add,tScalar_add]

theorem scalarNG_mul (a b : R.k) (X : R.NG) :
    R.scalarNG (a*b) X = R.scalarNG b X ≫ₐ R.scalarNG a X := by
  unfold scalarNG
  rw [map_mul,Mor.mul_def,tScalar_seq]

end ArithmeticIntersections.Arith


namespace Base

open FundamentalCurve.Shadow

variable (B : Base) [B.R.NeutralTensor]

theorem console_valid : Console.Valid (fun X : B.Live => X.val) B.R.scalarNG where
  one := B.R.scalarNG_one
  add := B.R.scalarNG_add
  mul := B.R.scalarNG_mul
  nat _ := fun _ => tScalar_nat ..
  tensor _ _ _ := tScalar_tensor_left ..
  faithful X := B.R.faithful_tRightNG X.property

variable [HaveConsole]

theorem console_faithful : B.console.Faithful :=
  HaveConsole.faithful _ B.console_valid

theorem screen_stable : B.console.screen.Stable :=
  HaveConsole.stable _ B.console_faithful

end Base
end OAI.NumberTheory.Langlands

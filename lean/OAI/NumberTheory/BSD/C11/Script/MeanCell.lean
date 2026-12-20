module

public import OAI.NumberTheory.BSD.C11.Script.Mean
public import OAI.NumberTheory.BSD.C11.B.QCell
public import OAI.NumberTheory.BSD.C11.Mural.Grading
import OAI.NumberTheory.BSD.C11.Mural.Degree

/-!
# Comparison of principal and linearized means for quaternionic degrees

Principal-cell means give the same means as in linear extension order,
by degree flatness.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

variable {ι : Type} [Fintype ι] {L : Type*} [RankLat L]
variable {D : QDegree ι L} {J : Type} [Fintype J]

namespace Net

theorem qMean_asGrading [LinearOrder J] (N : Net J L) (D : QDegree ι L) (i) :
    N.qMean D i = D.cellMean N.asGrading i := rfl

variable [PartialOrder J] {N : Net J L}

theorem QFlat.gradingRegular (h : N.QFlat D) : D.GradingRegular N.grading :=
  (h.probe 0).gradingRegular

theorem QFlat.qMean_eq_cellMean (h : N.QFlat D) (i : J) :
    N.qMean D i = D.cellMean N.grading (order (ι := J) i) := by
  apply QHerm.ext_eval
  intro x
  rw [eval_qMean, ← QDegree.cellMean_probe, ← div_eq_inv_mul]
  exact ((h.probe x).grading_cellMean i).symm

end Net

theorem Grading.qMean_toNet (g : Grading L) (D : QDegree ι L) (i) :
    g.toNet.qMean D i = D.cellMean g i := by
  rw [Net.qMean, Net.wt, hi_toNet, lo_toNet]
  rfl

end OAI.NumberTheory.BSD

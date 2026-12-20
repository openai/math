module

public import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Service
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.EI
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Persistence
import OAI.NumberTheory.BSD.RADCOM.Selector.Length

/-!
# Centered section degree

EI survives centering, with Euler given by lane costs centered.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Energy

public lemma Energy.Form.Q_center {B : Blocks} {v : Dims B}
    {ι : Type*} [Fintype ι] {w : ι → ℝ} {X : ι → Form v} {A : Form v}
    (hw : ∑ i, w i = 1) (ha : ∑ i, w i • X i = A) :
    (∑ i, w i • (X i - A).Q (X i - A)) =
      (∑ i, w i • (X i).Q (X i)) - A.Q A := by
  have hm : ∑ i, w i • A.Q (X i) = A.Q A := by
    rw [← ha]
    simp only [map_sum, map_smul]
  simp only [map_sub, _root_.sub_apply, Q_comm (X _) A, smul_sub,
    Finset.sum_sub_distrib, hm, ← Finset.sum_smul, hw, one_smul]
  abel

namespace C11.Grid
open Sheet Energy OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
variable {C : Sheet} [C.Ab] [C.Length] [C.Complete] [C.Linear KB] {W : C.Ob}
  {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  (g : Grid W I Λ) (A : Atlas I Λ)
variable [SectionBasic]

public theorem centeredEuler_eq (hr : W.rk = 1) :
    g.centeredEuler A =
      g.euler A - ((g.dLat A).deg ⊤).Q ((g.dLat A).deg ⊤) :=
  Form.Q_center (g.lane.sum_len_cut.trans hr) (g.dFacts A).deg_full.symm

public theorem centered_good [SectionEI] (hr : W.rk = 1) :
    (g.centered A).EIGood (g.centeredEuler A) := by
  rw [centeredEuler_eq _ _ hr]
  have h := (SectionEI.good g A).charge_top (-(g.dLat A).deg ⊤)
  have ht : total W.Lat = 1 := hr
  rw [Deg.shiftIncrement, Deg.avg, ht, inv_one, one_smul, one_smul, add_neg_cancel,
    map_zero, zero_sub] at h
  exact h

end C11.Grid
end OAI.NumberTheory.BSD.RADCOM

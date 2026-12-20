module

public import OAI.NumberTheory.BSD.C11.H.W.Raw
public import OAI.NumberTheory.BSD.C11.A.Center.Fee
public import OAI.NumberTheory.BSD.C11.A.Bridge.Net
public import OAI.NumberTheory.BSD.C11.GradeColumn.Defs
import OAI.NumberTheory.BSD.C11.A.Center.Initial
import OAI.NumberTheory.BSD.C11.Script.GradeBook
import OAI.NumberTheory.BSD.C11.Script.MeanCell
import OAI.NumberTheory.BSD.C11.GradeColumn.Sheet

/-!
# Cellwise means, weights and Bridge fee

Identification of the updated Bridge cost with the light fee of a Pick.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.Pick

open ShaFiniteness HeckeWeil.AR QHerm
open scoped Matrix

variable {C : Stage} [C.Tensor] [C.Full] {ℓ : Type} (P : Pick C ℓ)

section WordData
variable (w : Shape (Fin 2)) (j : w.idx → P.L)

/-- Product weight for grade tuple j. -/
def wordWt : ℝ := ∏ i, P.p (j i)

lemma wordWt_nonneg : 0 ≤ P.wordWt w j :=
  Finset.prod_nonneg (fun _ _ => P.p_nonneg _)

/-- Full quaternionic mean associated with j. -/
def wordMean : QHerm w.axis :=
  w.shifts (fun l => (P.mean l).cong P.mᴴ) j

/-- Shift subtracted to center the cell. -/
def wordShift : QHerm w.axis :=
  w.shifts P.shift j

lemma wordShift_eq : P.wordShift w j = ofReal (re (P.wordMean w j)) := by
  ext a b : 2
  rw [ofReal_apply, re_apply, wordMean, wordShift, Shape.shifts, Shape.shifts,
    blocks_apply, blocks_apply]
  split <;> rfl

lemma wordShift_real : ofReal (re (P.wordShift w j)) = P.wordShift w j := by
  rw [wordShift_eq, re_ofReal]

end WordData

variable [C.TensorFlat] [C.TensorVol] {P} {β : Set.Ioc (0:ℝ) 1}

variable (b : Book P.mural) (w : Duo P.X P.Y (Fin 2))
    {s : Sheet w.left.obj} {t : Sheet w.right.obj}
    {e : s.idx ≃ t.idx} {n : Mural (w.idx → P.L) s.obj t.obj}

lemma total_cell (hc : (b.mur w).Columns s t e n) (j : n.net.grading.I) :
    total (n.net.grading.Cell j) =
      Nat.card t.idx * P.wordWt w (n.net.idxEquiv.symm j) := by
  obtain ⟨j,rfl⟩ := n.net.idxEquiv.surjective j
  rw [Equiv.symm_apply_apply, n.net.total_idxCell, hc.wt, b.wt, Nat.card_congr e]
  rfl

lemma sum_cell (hc : (b.mur w).Columns s t e n)
    {f : n.net.grading.I → ℝ} {g : (w.idx → P.L) → ℝ}
    (hg : ∀ i, 0 < total (n.net.grading.Cell i) → f i = g (n.net.idxEquiv.symm i)) :
    (∑ i, total (n.net.grading.Cell i) * f i) = Nat.card t.idx * ∑ j, P.wordWt w j * g j := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv n.net.idxEquiv.symm _ _ fun i => ?_
  rw [← mul_assoc, ← total_cell b w hc]
  obtain h|h := (total_nonneg (n.net.grading.Cell i)).eq_or_lt
  · rw [← h, zero_mul, zero_mul]
  · rw [hg i h]

omit [C.TensorFlat] [C.TensorVol] in
lemma columns_rebase (hc : (b.mur w).Columns s t e n) :
    (b.mur (w.rebase P.ι)).Columns s t e n := by
  rwa [b.rebase]

namespace Good

variable (h : P.Good β)
include h

lemma column_flat (hc : (b.mur w).Columns s t e n) :
    n.net.QFlat ((P.initial.col w.left).d s) :=
  (h.blue.warps.qFlat_columns b h.flat _ (columns_rebase b w hc)).rebase _

lemma column_qMean (hc : (b.mur w).Columns s t e n)
    (j : w.idx → P.L) (hj : n.net.wt j ≠ 0) :
    n.net.qMean ((P.initial.col w.left).d s) j = P.wordMean w j := by
  rw [P.initial_d, n.net.qMean_rebase, wordMean, Shape.shifts_cong]
  rw [h.blue.warps.qMean_columns b h.flat _ (columns_rebase b w hc) hj]
  rfl

lemma column_cellMean (hc : (b.mur w).Columns s t e n)
    (i : n.net.grading.I) (hi : 0 < total (n.net.grading.Cell i)) :
    ((P.initial.col w.left).d s).cellMean n.net.grading i =
      P.wordMean w (n.net.idxEquiv.symm i) := by
  obtain ⟨j,rfl⟩ := n.net.idxEquiv.surjective i
  rw [n.net.total_idxCell] at hi
  rw [Equiv.symm_apply_apply]
  exact ((h.column_flat b w hc).qMean_eq_cellMean j).symm.trans
    (h.column_qMean b w hc j hi.ne')

lemma cost_eq_lightFee (hc : (b.mur w).Columns s t e n) (x : QCol w.axis) :
    Bridge.cost (((P.initial.col w.left).d s).probe x) β (P.initialFee w.left s x) n.net.grading
        (fun i => -(w.shifts P.shift (n.net.idxEquiv.symm i)).eval x) =
      P.lightFee β w.right t x := by
  rw [Bridge.cost, P.initialFee_eq h.blue, P.lightFee_eq, feeChange,
      mul_left_comm (Nat.card t.idx : ℝ), Nat.card_congr e]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl (sum_cell b w hc fun i hi => ?_))
  rw [QDegree.cellMean_probe, h.column_cellMean b w hc i hi]
  rfl

end Good
end OAI.NumberTheory.BSD.C11.Pick

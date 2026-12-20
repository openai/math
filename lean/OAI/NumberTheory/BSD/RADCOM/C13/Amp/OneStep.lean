module
public import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Context
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Boost
import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Geometry
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerWidth
import Mathlib.Tactic.Module

/-!
# One amplification step
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Amp

open Sheet OAI.NumberTheory.HeckeWeil.AR Pen

variable {T : Tower} {W : Coh} {d : ℕ}
variable {M : Marks d} {B : Pen T W.C} {N : HMat ℕ → W.G.Cut}
variable {ta tw : ℚ} {ν ρ : ℝ}

namespace Context

open QMat Function

variable (h : Context M B ta tw ν ρ N)
variable [T.Laws] [Steps] [W.Metric] [W.Strict]
variable {a w b δ : ℚ} (hb : ta < b) (ha : b < a) (hw : tw < w) (hδ : 0 < δ)
variable (ineq : (w : ℝ)*((w : ℝ)+δ) < ν*b*δ)
include h hb ha hw hδ ineq

private lemma pair {A H} (hA : Above ta A) (hH : Above tw H) (i : Fin d) :
    B.qdeg N (M.diag (update A i a) (update H i w)) ≤
    2 * B.qdeg N (M.diag (update A i ((a+b)/2)) (update H i (w+6*δ))) := by
  let f (a w) := M.diag (update A i a) (update H i w)
  let y := ((a-b)/2) • (unitRow (M.Y i)).sq
  have e (w) : f ((a+b)/2) w = f b w + y ∧ f a w = f b w + y + y := by
    simp only [f, y, M.diag_update_y]
    constructor <;> module
  change B.qdeg N (f a w) ≤ 2 * B.qdeg N (f _ _)
  rw [(e _).1]
  have q := half_pos (sub_pos.mpr ha)
  have atA := hA.update i (hb.trans ha)
  have atB := hA.update i hb
  have atW := hH.update i hw
  have atD := hH.update i (show tw < w+6*δ by linarith)
  have ez : f a (w+6*δ) - M.diag (update A i a) (update H i w) =
      (6*δ) • (unitRow (M.Z i)).sq := by
    simp only [f, M.diag_update_z]
    module
  refine h.boosted atA atW q rfl ?_ (axis_step _ q.le) ?_ ?_ ?_
    (h.diag atB atD) (e _).2 (h.put_diag atA atD) (h.put_diag atB atD)
  · rw [h.supp]
    exact axis_on (M.Y_mem_all i) _
  · change f a w - y ∈ _
    rw [(e w).2, add_sub_cancel_right, ← (e w).1]
    exact h.diag (hA.update i (by linarith)) atW
  · rw [ez]
    exact boost i h.marks (h.ta_nonneg.trans_lt hb) ha (h.tw_nonneg.trans_lt hw) hδ
      atB (hH.update i (by linarith)) ineq
  · rw [ez]
    exact axis_step _ (by positivity)

lemma all_pairs :
    B.qdeg N (M.tail a w) ≤ 2^d * B.qdeg N (M.tail ((a+b)/2) (w+6*δ)) := by
  let A (S : Finset (Fin d)) := fun i => if i ∈ S then (a+b)/2 else a
  let H (S : Finset (Fin d)) := fun i => if i ∈ S then w+6*δ else w
  have step (S : Finset (Fin d)) :
      B.qdeg N (M.tail a w) ≤ 2^S.card * B.qdeg N (M.diag (A S) (H S)) := by
    induction S using Finset.induction_on with
    | empty => simp [Marks.tail, A, H]
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ, _root_.mul_assoc]
      refine ih.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hA : Above ta (A S) := by intro j; dsimp only [A]; split <;> linarith
      have hH : Above tw (H S) := by intro j; dsimp only [H]; split <;> linarith
      have hpair := h.pair hb ha hw hδ ineq hA hH i
      rw [show update (A S) i a = A S from ?_, show update (H S) i w = H S from ?_,
        show update (A S) i ((a+b)/2) = A (insert i S) from ?_,
        show update (H S) i (w+6*δ) = H (insert i S) from ?_] at hpair
      · exact hpair
      all_goals funext j; by_cases e : j = i <;> simp [A, H, e, hi]
  simpa [Marks.tail, A, H] using step Finset.univ

end Context
end OAI.NumberTheory.BSD.RADCOM.C13.Amp

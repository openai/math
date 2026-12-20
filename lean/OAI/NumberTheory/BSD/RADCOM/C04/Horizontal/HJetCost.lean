module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs

import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Erase
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-! Horizontal packet cost bound proportional to the axis width. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Curve
variable (E : Curve)

/-- Site-dependent, width-independent coefficient. -/
def jetRate (P : E.Point KB) : ℝ :=
  max (E.height P) 0 + 2 * E.jetCostC

lemma jetRate_nonneg (P : E.Point KB) : 0 ≤ E.jetRate P := by
  unfold jetRate
  have := E.jetCostC_pos
  positivity

lemma jetCost_le {w b : ℝ} (hw : 0 < w) (hb : 0 < b) (P : E.Point KB) :
    E.jetCost w P b ≤ w * E.jetRate P := by
  unfold jetCost jetRate
  rw [mul_add]
  refine add_le_add (by gcongr; exact le_max_left ..) ?_
  have := E.jetCostC_pos
  calc
    _ ≤ E.jetCostC * b * (2 * w / b) :=
      mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one))
        (by positivity)
    _ = _ := by field_simp

end Curve

namespace Coh
open Sheet

variable (W : Coh) [W.Coords] (E : Curve)

lemma neg_deg_jet_le [JetLaw] {w b : ℝ} (hb : 0 < b) (hw : b ≤ w)
    (t : ℝ) (P : E.Point KB) :
    -W.deg (W.unary t w) (W.jet E t w P b) ≤
      w * (w * E.jetRate P) := by
  have pos := hb.trans_le hw
  exact le_trans (JetLaw.negative_deg_jet W E t P hb hw)
    ((mul_le_mul_of_nonneg_left (E.jetCost_le pos hb P) hb.le).trans
      (mul_le_mul_of_nonneg_right hw (mul_nonneg pos.le (E.jetRate_nonneg _))))

/-- Fee bound: per rank, the cost of an axis packet is at most axis
width times a site-dependent constant. For depths between 0 and axis
width. -/
lemma qdeg_hjet_le [JetLaw] [HorizontalAPI] [HJetAPI]
    {A : HMat ℕ} {s : Finset ℕ} {i : ℕ} (ha : A.DP s) (hi : i ∈ s)
    (a : Color) (P : (a.curve E).Point KB) {b : ℝ} (hb : 0 < b) (hw : b ≤ A.diagonal i) :
    W.qdeg (W.horiz E A) (W.hjet E a A i P b) ≤
      W.r (W.horiz E A) * (A.diagonal i * (a.curve E).jetRate P) := by
  have n := W.neutral_horiz E (ha.erase hi).toPD
  rw [qdeg, (W.neutral_horiz E ha.toPD).eq, zero_sub, W.horiz_factor E ha hi, hjet,
      (JetLaw.reg_jet ..).deg_mul_full n.bundle, n.eq, mul_zero, zero_add, ← neg_mul,
      W.r_mul, W.r_unary, max_eq_left (ha.pos hi).le, mul_right_comm (A.diagonal i)]
  exact mul_le_mul_of_nonneg_right (W.neg_deg_jet_le _ hb hw _ _) (W.r_nonneg _)

end Coh
end OAI.NumberTheory.BSD.RADCOM

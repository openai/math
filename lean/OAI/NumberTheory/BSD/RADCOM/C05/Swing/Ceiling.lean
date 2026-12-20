module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Static ceiling for degrees

One-sided bounds uniform in both stage and cut, including bounds relative to
rank and corank respectively.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy

variable {B : Blocks} {v : Dims B} (O : Orchard v)

/-- Cost bound per unit of rank. -/
def cost : ℝ := 1 + ∑ a, ‖O.g a‖

def ceiling : Form v := O.cost • (1 : Form v)

def whole : Form v := ∑ a, O.w a • O.g a

/-- Ceiling constraints on a degree. -/
structure Ceil (r : ℝ) (d : Form v) : Prop where
  upper : d ≤ r • O.ceiling
  relative : d - O.whole ≤ (1 - r) • O.ceiling
  perp (X : Form v) : 0 ≤ X → (∀ a, X.dot (O.g a) = 0) → X.dot d ≤ 0

lemma cost_pos : 0 < O.cost :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)

lemma norm_le_cost (a) : ‖O.g a‖ ≤ O.cost :=
  (Finset.single_le_sum (f := fun a => ‖O.g a‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)

lemma ceiling_nonneg : 0 ≤ O.ceiling := smul_nonneg O.cost_pos.le zero_le_one

lemma g_le (a) : O.g a ≤ O.ceiling :=
  (Form.le_norm_one _).trans (smul_le_smul_of_nonneg_right (O.norm_le_cost a) zero_le_one)

lemma neg_g_le (a) : - O.g a ≤ O.ceiling := by
  apply (Form.le_norm_one _).trans
  rw [norm_neg]
  exact smul_le_smul_of_nonneg_right (O.norm_le_cost a) zero_le_one

lemma whole_perp {X : Form v} (hp : ∀ a, X.dot (O.g a) = 0) :
    X.dot O.whole = 0 := by simp [whole, hp]

variable {O}

lemma Ceil.bound {r : ℝ} {d : Form v} (h : O.Ceil r d) (hr : r ≤ 1) : d ≤ O.ceiling :=
  h.upper.trans ((smul_le_smul_of_nonneg_right hr O.ceiling_nonneg).trans_eq (one_smul ..))

lemma Basic.ceil (h : O.Basic) {i U} (hu : O.Fresh i U) : O.Ceil (O.r i U) (O.d i U) := by
  let e := Fintype.equivFin O.Lane
  let : LinearOrder O.Lane := LinearOrder.lift' e e.injective
  have hs := h.grade_sum h.toSetup i U
  constructor
  · apply (h.d_le hu).trans
    rw [← hs, Finset.sum_smul]
    exact Finset.sum_le_sum fun a _ =>
      smul_le_smul_of_nonneg_left (O.g_le a) (h.grade_nonneg h.toSetup i U a)
  · apply (sub_le_sub (h.d_le hu) le_rfl).trans
    rw [whole, ← hs, ← h.weight_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_smul]
    apply Finset.sum_le_sum
    intro a _
    rw [← sub_smul, ← neg_sub, neg_smul, ← smul_neg]
    exact smul_le_smul_of_nonneg_left (O.neg_g_le a) (sub_nonneg.mpr (h.grade_le h.toSetup i U a))
  · intro X hx hp
    apply (Form.monotone_dot hx (h.d_le hu)).trans
    simp [hp]

end OAI.NumberTheory.BSD.RADCOM.Orchard

module

public import OAI.NumberTheory.Langlands.DegreeAlgebra
import Mathlib.Tactic.Ring

/-!
# Basic lemmas on the net objective and profit
-/

public section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L) {s t : ℝ}

theorem net_supermod (t : ℝ) : Supermodular (D.net t) := by
  rw [D.net_eq]
  exact supermod _

@[simp]
theorem net_bot (t : ℝ) : D.net t ⊥ = 0 := by
  rw [D.net_eq, bot]

omit [CutOK L] in
@[simp] theorem net_zero (x : L) : D.net 0 x = D x := by
  simp [net]

omit [CutOK L] in
@[simp] theorem net_ne_top (t : ℝ) (x : L) : D.net t x ≠ ⊤ := by
  rw [net, sub_eq_add_neg, ← EReal.coe_neg]
  exact EReal.add_ne_top (D.ne_top _) (EReal.coe_ne_top _)

omit [CutOK L] in
theorem net_ne_bot (t : ℝ) (x : L) : D.net t x ≠ ⊥ ↔ D x ≠ ⊥ := by
  rw [net, sub_eq_add_neg, ← EReal.coe_neg, EReal.add_ne_bot_iff, and_iff_left (EReal.coe_ne_bot _)]

omit [CutOK L] in
@[simp] theorem net_eq_bot (t : ℝ) (x : L) : D.net t x = ⊥ ↔ D x = ⊥ :=
  not_iff_not.mp (D.net_ne_bot t x)

omit [CutOK L] in
theorem net_shift (t s : ℝ) (x : L) :
    D.net t x = D.net s x + ↑((s-t)*rk x) := by
  simp only [net, sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
  congr 2
  ring


theorem net_antitone (x : L) : Antitone (fun t => D.net t x) :=
  fun _ _ h => by
    show D.net _ x ≤ D.net _ x
    simp only [net, sub_eq_add_neg, ← EReal.coe_neg]
    exact add_le_add le_rfl <| EReal.coe_le_coe_iff.mpr <|
      neg_le_neg <| mul_le_mul_of_nonneg_right h (rk_nonneg x)

theorem coe_profit (t : ℝ) : (D.profit t : EReal) = ⨆ x, D.net t x := by
  apply EReal.coe_toReal
  · rw [D.net_eq]
    obtain ⟨C,h⟩ := (D + flat (-t)).bounded
    exact ((iSup_le h).trans_lt (EReal.coe_lt_top C)).ne
  · have hb := le_iSup (D.net t) ⊥
    rw [net_bot] at hb
    exact ((show (⊥ : EReal) < 0 by simp).trans_le hb).ne'

theorem net_le_profit (t : ℝ) (x : L) : D.net t x ≤ D.profit t := by
  rw [coe_profit]
  exact le_iSup _ _

theorem profit_le {B : ℝ} (h : ∀ x, D.net t x ≤ B) : D.profit t ≤ B := by
  rw [← EReal.coe_le_coe_iff, coe_profit]
  exact iSup_le h

theorem profit_nonneg (t : ℝ) : 0 ≤ D.profit t :=
  EReal.coe_nonneg.mp ((D.net_bot t).symm.le.trans (D.net_le_profit t ⊥))

theorem total_sub_le_profit (t : ℝ) : D.total - t*rk (⊤ : L) ≤ D.profit t := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_sub, coe_total]
  exact D.net_le_profit t ⊤


theorem profit_antitone : Antitone D.profit :=
  fun _ _ h => D.profit_le fun x => (D.net_antitone x h).trans (D.net_le_profit _ _)

theorem profit_sub_le (h : s ≤ t) :
    D.profit s - D.profit t ≤ (t-s)*rk (⊤ : L) := by
  rw [sub_le_iff_le_add']
  apply D.profit_le
  intro x
  rw [D.net_shift s t, EReal.coe_add]
  exact add_le_add (D.net_le_profit t x) (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left (rk_mono le_top) (sub_nonneg.mpr h)))

theorem abs_profit_sub_le (s t : ℝ) :
    |D.profit s - D.profit t| ≤ |s-t| * rk (⊤ : L) := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (D.profit_antitone h)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact D.profit_sub_le h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (D.profit_antitone h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact D.profit_sub_le h

theorem profit_mono (E : Degree L) (h : ∀ x, D x ≤ E x) (t : ℝ) :
    D.profit t ≤ E.profit t := by
  refine D.profit_le fun x => le_trans ?_ (E.net_le_profit t x)
  simp only [net, sub_eq_add_neg]
  exact add_le_add (h x) le_rfl

end OAI.NumberTheory.Langlands.Degree


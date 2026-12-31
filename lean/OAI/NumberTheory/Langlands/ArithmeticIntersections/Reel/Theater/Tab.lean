module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Snapshot
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Loss estimates in context

Contextual loss is the difference in the call against a shifted
reference after meeting the first entry with its proposed replacement,
averaged over shifts `-t` representing complementary displacements.
At all strikes it is at most the gap, and it's exactly zero at and
above a displacement bound. Only the strict tail matters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater

open Combinatorics.Langlands

open Set MeasureTheory

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

section

/-- Single loss at one strike. -/
def debit (r e s : S A) : ℝ :=
  gap e r - gap (e ⊓ s) r

theorem debit_eq (r e s : S A) : debit r e s = gap e ((e ⊓ s) ⊔ r) := by
  rw [debit, sub_eq_iff_eq_add, ← gap_chain, sup_inf_self]

theorem debit_nonneg (r e s : S A) : 0 ≤ debit r e s := by rw [debit_eq]; exact gap_nonneg ..

theorem debit_reference {r t : S A} (h : r ≤ t) (e s : S A) :
    debit t e s ≤ debit r e s := by
  rw [debit_eq, debit_eq]
  exact gap_anti_right (sup_le_sup le_rfl h) _

theorem debit_le_gap (r e s : S A) : debit r e s ≤ gap e s := by
  rw [debit_eq]
  calc
    _ ≤ gap e (e ⊓ s) := gap_anti_right le_sup_left _
    _ = _ := by simp only [gap, ← inf_assoc, inf_idem]

theorem debit_zero_of_le {r e : S A} (he : e ≤ r) (s : S A) : debit r e s = 0 := by
  rw [debit_eq, gap_eq_zero]
  exact he.trans le_sup_right

theorem debit_sup (r e s f t : S A) :
    debit r (e ⊔ f) (s ⊔ t) ≤ debit r e s + debit r f t := by
  rw [debit_eq, debit_eq, debit_eq]
  refine (gap_sup₂_left ..).trans (add_le_add (gap_anti_right ?_ _) (gap_anti_right ?_ _))
  · exact sup_le_sup (inf_le_inf le_sup_left le_sup_left) le_rfl
  · exact sup_le_sup (inf_le_inf le_sup_right le_sup_right) le_rfl

theorem rank_le_add_debit {r f : S A} (h : r ≤ f) (g e s : S A) :
    rk (e ⊔ f) ≤ rk (s ⊔ g) + gap f g + debit r e s := by
  have a : rk ((e ⊓ s) ⊔ f) ≤ rk (s ⊔ g) + gap f g := by
    rw [add_comm, ← sub_le_iff_le_add]
    refine (sub_rk_le_gap ..).trans ?_
    simpa only [gap_eq_zero.mpr inf_le_right, zero_add] using gap_sup₂ (e ⊓ s) f s g
  have b := debit_reference h e s
  rw [debit, gap_eq, gap_eq] at b
  linarith

theorem continuous_debit (r e s : S A) :
    Continuous (fun t => debit (shift r (-t)) e s) :=
  ((continuous_gap_shift ..).comp continuous_neg).sub
    ((continuous_gap_shift ..).comp continuous_neg)

end

variable (μ : Measure ℝ)

theorem tab_def (r e s : S A) :
    tab μ r e s = ∫ t, debit (shift r (-t)) e s ∂μ := rfl

theorem tab_nonneg (r e s : S A) : 0 ≤ tab μ r e s :=
  (tab_def μ r e s).symm ▸ integral_nonneg (fun _ => debit_nonneg ..)

theorem tab_dirac (g : ℝ) (r e s : S A) :
    tab (Measure.dirac g) r e s = debit (shift r (-g)) e s := by
  rw [tab_def, integral_dirac]

theorem tab_act (i : Row.Iso A B) (r e s : S A) :
    tab μ (S.act i r) (S.act i e) (S.act i s) = tab μ r e s := by
  simp only [tab, ← S.act_inf, ← S.act_shift, S.gap_act]

theorem tab_shift (r e s : S A) (h : ℝ) :
    tab μ (shift r h) (shift e h) (shift s h) = tab μ r e s := by
  unfold tab
  apply integral_congr_ae
  filter_upwards with t
  rw [shift_shift, add_comm, ← shift_shift, ← shift_inf, gap_shift_shift, gap_shift_shift]

theorem tab_pad (r e s : S A) (v : S B) :
    tab μ (S.mul r v) (S.mul e v) (S.mul s v) = tab μ r e s := by
  simp only [tab, ← S.shift_mul, ← S.mul_inf_left, S.gap_mul_left]

section
variable [IsFiniteMeasure μ]

theorem integrable_debit (r e s : S A) :
    Integrable (fun t => debit (shift r (-t)) e s) μ :=
  .of_bound (continuous_debit ..).aestronglyMeasurable (gap e s)
    (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_of_nonneg (debit_nonneg ..)]
      exact debit_le_gap ..)

theorem tab_reference {r t : S A} (h : r ≤ t) (e s : S A) :
    tab μ t e s ≤ tab μ r e s := by
  rw [tab_def, tab_def]
  exact integral_mono (integrable_debit ..) (integrable_debit ..)
    fun _ => debit_reference (shift_mono_left _ h) ..

theorem tab_sup (r e s f t : S A) :
    tab μ r (e ⊔ f) (s ⊔ t) ≤ tab μ r e s + tab μ r f t := by
  simp only [tab_def]
  rw [← integral_add (integrable_debit ..) (integrable_debit ..)]
  exact integral_mono (integrable_debit ..) ((integrable_debit ..).add (integrable_debit ..))
    fun _ => debit_sup ..

theorem tab_le {r e : S A} {h : ℝ} (he : e ≤ shift r h) (s : S A) :
    tab μ r e s ≤ μ.real (Ioi (-h)) * gap e s := by
  calc
    _ ≤ ∫ t, (Ioi (-h)).indicator (fun _ => gap e s) t ∂μ := by
      rw [tab_def]
      refine integral_mono (integrable_debit ..)
        ((integrable_const _).indicator measurableSet_Ioi) fun t => ?_
      by_cases ht : -h < t
      · simpa [ht] using debit_le_gap (shift r (-t)) e s
      · have := he.trans (shift_mono_right _ (show h ≤ -t by linarith))
        simp [ht, debit_zero_of_le this]
    _ = _ := by rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul]

end

theorem tab_le_gap [IsProbabilityMeasure μ] (r e s : S A) :
    tab μ r e s ≤ gap e s := by
  rw [tab_def]
  simpa using integral_mono (integrable_debit μ r e s) (integrable_const (gap e s))
    fun _ => debit_le_gap ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater

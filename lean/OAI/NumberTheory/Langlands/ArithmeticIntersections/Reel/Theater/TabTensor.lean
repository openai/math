module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tab
public import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.TwoPointApartments
import OAI.Probability.Langlands.Quantile
import OAI.Probability.Langlands.CallConvolution
import OAI.NumberTheory.Langlands.LMS.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Loss under tensor

The contextual charge tensors by convolving displacement laws.
The loss on replacing two factors by smaller ones is bounded by
the sum of individual losses. Indeed the second loss is with the
first factor already decreased, so its complementary displacement
is already stochastically smaller.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Theater

open Geometry.Langlands MeasureTheory.Langlands Probability.Langlands

open Filter _root_.MeasureTheory Set

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

section

variable (x : S A) {y z : S A}

theorem tail_le (h : y ≤ z) (t : ℝ) :
    (displacement x y).real (Ioi t) ≤ (displacement x z).real (Ioi t) := by
  apply le_of_tendsto (tendsto_real_Ioi_right _ _)
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  refine (measureReal_mono Ioi_subset_Ici_self).trans (BT.tail_le_of_inf x y ?_ hu)
  rw [sub_self, shift_zero]
  exact inf_le_right.trans h

private theorem quant_le (h : y ≤ z) (r : ℝ) :
    quantile (displacement x y) r ≤ quantile (displacement x z) r := by
  have e : (displacement x y).real univ = (displacement x z).real univ := by simp
  by_cases hr : r ∈ Ioo 0 ((displacement x y).real univ)
  · apply (quantile_le_iff hr).mpr
    rw [e] at hr
    refine ((quantile_le_iff hr).mp le_rfl).trans ?_
    rw [real_Iic, real_Iic, e]
    exact sub_le_sub le_rfl (tail_le x h _)
  · rw [quantile_of_notMem hr]
    rw [e] at hr
    rw [quantile_of_notMem hr]

theorem integral_displacement_mono (h : y ≤ z) {f : ℝ → ℝ} (m : Monotone f)
    (a : Integrable f (displacement x y)) (b : Integrable f (displacement x z)) :
    (∫ t, f t ∂(displacement x y)) ≤ ∫ t, f t ∂(displacement x z) := by
  rw [← integral_quantile_comp _ a.aestronglyMeasurable,
    ← integral_quantile_comp _ b.aestronglyMeasurable]
  have a := ((quantile_mp _).integrable_comp a.aestronglyMeasurable).mpr a
  have b := ((quantile_mp _).integrable_comp b.aestronglyMeasurable).mpr b
  simp only [displacement_univ] at *
  exact integral_mono a b fun r => m (quant_le x h r)

theorem tab_displacement_mono (h : y ≤ z) (r e s : S B) :
    tab (displacement x y) r e s ≤ tab (displacement x z) r e s := by
  rw [tab_def, tab_def]
  exact integral_displacement_mono x h
    (fun _ _ k => debit_reference (shift_mono_right _ (neg_le_neg k)) ..)
    (integrable_debit ..) (integrable_debit ..)

end

/-- Condition on the outer context. -/
theorem tab_conv (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (r e s : S A) :
    tab (μ ∗ ν) r e s = ∫ t, tab ν (shift r (-t)) e s ∂μ ∧
    Integrable (fun t => tab ν (shift r (-t)) e s) μ := by
  simp only [tab_def, shift_shift, ← neg_add]
  have i := integrable_debit (μ ∗ ν) r e s
  have ip := (integrable_map_measure i.aestronglyMeasurable measurable_add.aemeasurable).mp i
  exact ⟨(integral_map measurable_add.aemeasurable i.aestronglyMeasurable).trans
    (integral_prod _ ip), ip.integral_prod_left⟩

private theorem payoff_sub (ν : Measure ℝ) [IsFiniteMeasure ν] (i : Integrable id ν)
    (r e s : S A) (n : ℝ) :
    callPayoff (displacement r e ∗ ν) n - callPayoff (displacement r (e ⊓ s) ∗ ν) n =
      tab ν (shift r n) e s := by
  rw [callPayoff_conv (integrable_displacement ..) i,
    callPayoff_conv (integrable_displacement ..) i,
    ← integral_sub (integrable_callPayoff_sub (integrable_displacement ..) i n)
      (integrable_callPayoff_sub (integrable_displacement ..) i n)]
  simp only [callPayoff_displacement, tab, shift_shift, sub_eq_add_neg]

variable (conv : S.Convolution)

include conv

/-- Loss changing only the left factor; call-strike shifted by the
right partner's displacement. -/
theorem gap_sub_left (r e s : S A) (t f : S B) (n : ℝ) :
    gap (S.mul e f) (shift (S.mul r t) n) -
      gap (S.mul (e ⊓ s) f) (shift (S.mul r t) n) =
    tab (displacement t f) (shift r n) e s := by
  rw [← callPayoff_displacement, ← callPayoff_displacement, conv, conv]
  exact payoff_sub _ (integrable_displacement ..) _ _ _ _

theorem gap_sub_right (r e : S A) (t f g : S B) (n : ℝ) :
    gap (S.mul e f) (shift (S.mul r t) n) -
      gap (S.mul e (f ⊓ g)) (shift (S.mul r t) n) =
    tab (displacement r e) (shift t n) f g := by
  rw [← callPayoff_displacement, ← callPayoff_displacement, conv, conv, Measure.conv_comm,
    Measure.conv_comm (displacement r e)]
  exact payoff_sub _ (integrable_displacement ..) _ _ _ _

theorem debit_tensor (r e s : S A) (t f g : S B) (n : ℝ) :
    debit (shift (S.mul r t) n) (S.mul e f) (S.mul s g) ≤
      tab (displacement t f) (shift r n) e s + tab (displacement r e) (shift t n) f g := by
  refine le_trans ?_ (add_le_add le_rfl
    (tab_displacement_mono r (inf_le_left (b := s)) _ _ _))
  rw [← gap_sub_left conv, ← gap_sub_right conv, sub_add_sub_cancel, debit]
  apply sub_le_sub_left
  exact gap_mono_left (le_inf (S.mul_mono inf_le_left inf_le_left)
    (S.mul_mono inf_le_right inf_le_right)) _

theorem tab_tensor (μ : Measure ℝ) [IsFiniteMeasure μ] (r e s : S A) (t f g : S B) :
    tab μ (S.mul r t) (S.mul e f) (S.mul s g) ≤
      tab (μ ∗ displacement t f) r e s + tab (μ ∗ displacement r e) t f g := by
  obtain ⟨h, i⟩ := tab_conv μ (displacement t f) r e s
  obtain ⟨k, j⟩ := tab_conv μ (displacement r e) t f g
  rw [tab_def, h, k, ← integral_add i j]
  exact integral_mono (integrable_debit ..) (i.add j) fun _ => debit_tensor conv ..

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

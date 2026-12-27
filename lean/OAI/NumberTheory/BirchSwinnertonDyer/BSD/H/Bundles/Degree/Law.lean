module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Call
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Calls

/-!
# Slope law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open BSD.SharedCat Filter Topology Set
open scoped NNReal

variable {X : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]

namespace Degree
open MeasureTheory

variable (D : Degree X)

/-- Harder–Narasimhan slope measure. -/
def law : Measure ℝ :=
  Classical.epsilon fun μ ↦ IsFiniteMeasure μ ∧ μ.real univ = size (⊤ : X) ∧
    (∀ s, μ.real (Ici s) = size (D.level s)) ∧ (∀ s, μ.real (Ioi s) = size (D.strict s))

variable [CompleteSpace X]

private theorem spec : IsFiniteMeasure D.law ∧ D.law.real univ = size (⊤ : X) ∧
    (∀ s, D.law.real (Ici s) = size (D.level s)) ∧
    (∀ s, D.law.real (Ioi s) = size (D.strict s)) := by
  unfold law
  refine Classical.epsilon_spec (P2.exists_law_of_tail (ge := fun s ↦ size (D.level s))
    (mass := size (⊤ : X)) (gt := fun s ↦ size (D.strict s))
    (fun _ _ h ↦ size_mono (D.strict_anti h)) ?_ ?_ ?_ ?_)
  · simpa only [size_bot] using! (continuous_size.tendsto _).comp (lim_high D.wins_strict)
  · exact (continuous_size.tendsto _).comp (lim_low D.wins_strict)
  · exact fun s ↦ (continuous_size.tendsto _).comp (lim_left D.wins_strict s)
  · exact fun s ↦ (continuous_size.tendsto _).comp (lim_right D.wins_strict s)

instance : IsFiniteMeasure D.law := D.spec.1

theorem law_univ : D.law.real univ = size (⊤ : X) := D.spec.2.1

theorem law_Ici (s : ℝ) : D.law.real (Ici s) = size (D.level s) := D.spec.2.2.1 s
theorem law_Ioi (s : ℝ) : D.law.real (Ioi s) = size (D.strict s) := D.spec.2.2.2 s

theorem law_Iio (s : ℝ) :
    D.law.real (Iio s) = size (⊤ : X) - size (D.level s) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, law_univ, law_Ici]

private theorem law_call_aux (s : ℝ) :
    Integrable (fun t ↦ max (t-s) 0) D.law ∧ ∫ t, max (t-s) 0 ∂D.law = D.call s := by
  refine P2.integral_call_eq measurable_id' ?_ D.lim_call s
  intro x y
  change (y-x) * -D.law.real (Ici x) ≤ _
  rw [law_Ici]
  exact (D.wins_level x).subgradient y

theorem integral_call (s : ℝ) : ∫ t, max (t-s) 0 ∂D.law = D.call s := (D.law_call_aux s).2

theorem integrable_call (s : ℝ) : Integrable (fun t ↦ max (t-s) 0) D.law :=
  (D.law_call_aux s).1

theorem law_Iic (s : ℝ) :
    D.law.real (Iic s) = size (⊤ : X) - size (D.strict s) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, law_univ, law_Ioi]

private theorem law_put_aux (s : ℝ) :
    Integrable (fun t ↦ max (s-t) 0) D.law ∧ ∫ t, max (s-t) 0 ∂D.law = D.put s := by
  have key (x y : ℝ) :
      (y-x) * -D.law.real {t | x ≤ -t} ≤ D.put (-y) - D.put (-x) := by
    have e : {t | x ≤ -t} = Iic (-x) := by
      ext t; change x ≤ -t ↔ t ≤ -x
      constructor <;> intro h <;> linarith
    rw [e, law_Iic, put, put]
    linarith only [(D.wins_strict (-x)).subgradient (-y)]
  simpa only [neg_neg, sub_neg_eq_add, add_comm _ s, ← sub_eq_add_neg] using!
    P2.integral_call_eq (S := fun t ↦ -t) (f := fun t ↦ D.put (-t)) measurable_id'.neg
      key (D.lim_put.comp tendsto_neg_atTop_atBot) (-s)

theorem integral_put (s : ℝ) : ∫ t, max (s-t) 0 ∂D.law = D.put s := (D.law_put_aux s).2

theorem integrable_put (s : ℝ) : Integrable (fun t ↦ max (s-t) 0) D.law :=
  (D.law_put_aux s).1


private theorem pos_neg (t : ℝ) : max (t-0) 0 - max (0-t) 0 = t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring

theorem integrable : Integrable (fun t ↦ t) D.law :=
  ((D.integrable_call 0).sub (D.integrable_put 0)).congr (Eventually.of_forall pos_neg)

theorem integral : ∫ t, t ∂D.law = D.val ⊤ := by
  have h := integral_sub (D.integrable_call 0) (D.integrable_put 0)
  simp only [pos_neg, integral_call, integral_put, put] at h
  rw [h]
  ring

theorem call_zero_iff (s : ℝ) : D.call s = 0 ↔ ∀ᵐ t ∂D.law, t ≤ s := by
  rw [← integral_call, integral_eq_zero_iff_of_nonneg
    (by intro; exact le_max_right _ _) (D.integrable_call s)]
  simp only [EventuallyEq, Pi.zero_apply, max_eq_right_iff, sub_nonpos]

theorem put_zero_iff (s : ℝ) : D.put s = 0 ↔ ∀ᵐ t ∂D.law, s ≤ t := by
  rw [← integral_put, integral_eq_zero_iff_of_nonneg
    (by intro; exact le_max_right _ _) (D.integrable_put s)]
  simp only [EventuallyEq, Pi.zero_apply, max_eq_right_iff, sub_nonpos]

theorem law_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable (fun t ↦ t) μ)
    (h : ∀ s, D.call s = ∫ t, max (t-s) 0 ∂μ) : D.law = μ :=
  P2.ext_of_integral_call D.integrable hi (fun s ↦ (D.integral_call s).trans (h s))

variable {Y : Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  (E : Degree Y)

/-- Call on convolution. -/
def conv (s : ℝ) := ∫ t, D.call (s-t) ∂E.law

variable [CompleteSpace Y]


private theorem isum :
    Integrable (fun p ↦ p.1+p.2) (D.law.prod E.law) :=
  (D.integrable.comp_fst _).add (E.integrable.comp_snd _)

private theorem inner (s y : ℝ) :
    ∫ x, max (x+y-s) 0 ∂D.law = D.call (s-y) := by
  simp only [show ∀ x : ℝ, x+y-s = x-(s-y) from fun _ ↦ by ring, integral_call]

theorem conv_integrable (s : ℝ) : Integrable (fun t ↦ D.call (s-t)) E.law :=
  (P2.integrable_call (D.isum E) s).integral_prod_right.congr (Eventually.of_forall (D.inner s))

theorem law_conv_integrable : Integrable (fun t ↦ t) (D.law ∗ E.law) := by
  unfold Measure.conv
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact D.isum E

theorem law_conv (s : ℝ) :
    ∫ t, max (t-s) 0 ∂(D.law ∗ E.law) = D.conv E s := by
  unfold Measure.conv
  rw [integral_map (by fun_prop) (by fun_prop), integral_prod_symm _ (P2.integrable_call (D.isum E) s)]
  simp only [inner, conv]

theorem conv_comm (s : ℝ) : D.conv E s = E.conv D s := by
  rw [← law_conv, ← law_conv, Measure.conv_comm]

end Degree
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

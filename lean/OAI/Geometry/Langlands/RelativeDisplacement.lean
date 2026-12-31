module

public import OAI.NumberTheory.Langlands.BTIntervalCompleteness
public import OAI.Probability.Langlands.ProbabilityDefs
public import Mathlib.Analysis.Convex.Function
import OAI.Geometry.Langlands.ClosedMidpointInduction
import OAI.Probability.Langlands.CallPair

/-!
# Relative displacement

Apply inversion of integrable call pairs to the two gap-strike functions.
-/

public section

open MeasureTheory Set

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands Probability.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] (x y : X)

theorem convexOn_gap_shift : ConvexOn ℝ univ (fun s => gap y (shift x s)) := by
  have aux (s t : ℝ) (h : s ≤ t) :
      gap y (shift x ((s + t) / 2)) ≤ (gap y (shift x s) + gap y (shift x t)) / 2 := by
    let a := (t - s) / 2
    have hy := le_shift y (t := a) (by unfold a; linarith)
    have hx := shift_mono_right x (show s + a ≤ t by unfold a; linarith)
    have hs := gap_sup_add_gap_inf (shift y a) y (shift x (s + a)) (shift x t)
    rw [sup_eq_left.mpr hy, inf_eq_right.mpr hy, sup_eq_right.mpr hx, inf_eq_left.mpr hx,
      gap_shift_left, gap_shift_left, shift_shift, shift_shift,
      add_neg_cancel_right, show s + a = (s + t) / 2 by unfold a; ring,
      show t + -a = (s + t) / 2 by unfold a; ring] at hs
    linarith
  refine convexOn_univ_of_mid (continuous_gap_shift ..) ?_
  intro s t
  rcases le_total s t with h | h
  · exact aux s t h
  · simpa only [add_comm] using aux t s h

theorem displacement_spec :
    IsFiniteMeasure (displacement x y) ∧
    (displacement x y).real univ = BT.mass X ∧
    MemLp id 2 (displacement x y) ∧
    (∫ t, t ∂(displacement x y)) = rk y - rk x ∧
    callPayoff (displacement x y) = (fun s => gap y (shift x s)) ∧
    callPayoff ((displacement x y).map Neg.neg) = (fun s => gap x (shift y s)) := by
  have h (t : ℝ) :
      gap y (shift x t) - gap x (shift y (-t)) = rk y - rk x - BT.mass X * t := by
    rw [← gap_shift_left x y t, gap_sub_gap_swap, rk_shift]
    ring
  have hi (u v : X) : IntegrableOn (fun s => gap v (shift u s)) (Ioi 0) :=
    (BT.integrable_gap ..).mono_set Ioi_subset_Ici_self
  obtain ⟨μ, hfin, hm, hL, hr, hc, hc'⟩ := exists_callPayoff_pair
    (convexOn_gap_shift ..) (convexOn_gap_shift ..)
    (fun _ => gap_nonneg ..) (fun _ => gap_nonneg ..) (hi ..) (hi ..) h
  obtain ⟨hf, hsq, hcall⟩ : IsFiniteMeasure (displacement x y) ∧
      Integrable (fun t => t ^ 2) (displacement x y) ∧
      ∀ s, callPayoff (displacement x y) s = gap y (shift x s) := by
    have hex : ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ Integrable (fun t => t ^ 2) ν ∧
        ∀ s, callPayoff ν s = gap y (shift x s) := ⟨μ, hfin, hL.integrable_sq, congrFun hc⟩
    exact Classical.epsilon_spec hex
  have hL' : MemLp id 2 (displacement x y) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hsq
  rw [measure_ext_of_callPayoff (hL'.integrable (by norm_num)) (hL.integrable (by norm_num))
    (fun s => (hcall s).trans (congrFun hc.symm s))]
  exact ⟨hfin, hm, hL, hr, hc, hc'⟩

instance : IsFiniteMeasure (displacement x y) := (displacement_spec x y).1

@[simp] theorem displacement_univ : (displacement x y).real univ = BT.mass X :=
  (displacement_spec x y).2.1

theorem memLp_displacement : MemLp id 2 (displacement x y) :=
  (displacement_spec x y).2.2.1

theorem integrable_displacement : Integrable id (displacement x y) :=
  (memLp_displacement ..).integrable (by norm_num)

theorem integral_displacement : (∫ t, t ∂(displacement x y)) = rk y - rk x :=
  (displacement_spec x y).2.2.2.1

theorem callPayoff_displacement (s : ℝ) :
    callPayoff (displacement x y) s = gap y (shift x s) :=
  congrFun (displacement_spec x y).2.2.2.2.1 s

theorem integral_max_displacement (s : ℝ) :
    ∫ t, max (t - s) 0 ∂(displacement x y) = gap y (shift x s) :=
  callPayoff_displacement x y s

theorem displacement_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable id μ)
    (h : ∀ s, callPayoff μ s = gap y (shift x s)) : displacement x y = μ :=
  measure_ext_of_callPayoff (integrable_displacement ..) hi
    (fun s => (callPayoff_displacement ..).trans (h s).symm)

theorem map_neg_displacement :
    (displacement x y).map Neg.neg = displacement y x :=
  (displacement_eq y x (integrable_id_map_neg (integrable_displacement ..))
    (congrFun (displacement_spec x y).2.2.2.2.2)).symm

theorem integral_max_sub_displacement (s : ℝ) :
    ∫ t, max (s - t) 0 ∂(displacement x y) = gap (shift x s) y := by
  rw [gap_shift_left, ← integral_max_displacement, ← map_neg_displacement x y,
    integral_map measurable_neg.aemeasurable (by fun_prop)]
  simp only [neg_neg, add_comm, sub_eq_add_neg]

theorem integral_abs_displacement :
    ∫ t, |t| ∂(displacement x y) = rdist x y := by
  have hi := integrable_displacement x y
  have hl : Integrable (fun t => max (0 - t) 0) (displacement x y) :=
    ((integrable_const 0).sub hi).sup (integrable_const 0)
  calc
    _ = ∫ t, max (t - 0) 0 + max (0 - t) 0 ∂(displacement x y) := by
        simp [max_zero_add_max_neg_zero_eq_abs_self]
    _ = _ := by
        rw [integral_add (integrable_hinge hi 0) hl, integral_max_displacement,
          integral_max_sub_displacement, shift_zero, rdist, add_comm]

theorem integral_max_sq_displacement (s : ℝ) :
    ∫ t, max (t - s) 0 ^ 2 ∂(displacement x y) = sqGap y (shift x s) := by
  rw [← integral_callPayoff (integrable_displacement ..), sqGap_shift_right]
  simp only [callPayoff_displacement]

theorem integral_tail_displacement {s : ℝ} (hs : 0 ≤ s) :
    ∫ t, max (|t| - s) 0 ^ 2 ∂(displacement x y) = tail₂ x y s ^ 2 := by
  rw [integral_sq_abs_tail (memLp_displacement ..) hs, map_neg_displacement, tail₂_sq]
  simp only [callPayoff_displacement, sqGap_shift_right]
  ring

theorem integral_sq_displacement :
    ∫ t, t ^ 2 ∂(displacement x y) = d₂ x y ^ 2 := by
  simpa using integral_tail_displacement x y le_rfl

theorem displacement_shift_shift (a b : ℝ) :
    displacement (shift x a) (shift y b) = (displacement x y).map (· + (b - a)) := by
  apply displacement_eq
  · exact (integrable_id_map (by fun_prop)).mpr
      ((integrable_displacement ..).add (integrable_const _))
  · intro s
    rw [callPayoff_map_add_const, callPayoff_displacement, gap_shift_left, shift_shift,
      shift_shift]
    rw [show a + (s + -b) = s - (b - a) by ring]

theorem ae_displacement_le {s : ℝ} :
    (∀ᵐ t ∂(displacement x y), t ≤ s) ↔ y ≤ shift x s := by
  rw [← gap_eq_zero, ← integral_max_displacement, integral_eq_zero_iff_of_nonneg
    (f := fun t => max (t - s) 0) (fun _ => le_max_right ..)
    (integrable_hinge (integrable_displacement ..) _)]
  simp [Filter.EventuallyEq]

theorem le_ae_displacement {s : ℝ} :
    (∀ᵐ t ∂(displacement x y), s ≤ t) ↔ shift x s ≤ y := by
  rw [shift_le_iff, ← ae_displacement_le, ← map_neg_displacement x y,
    ae_map_iff measurable_neg.aemeasurable measurableSet_Iic]
  simp

theorem displacement_self :
    displacement x x = ENNReal.ofReal (BT.mass X) • Measure.dirac 0 := by
  have : IsFiniteMeasure (ENNReal.ofReal (BT.mass X) • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
  apply displacement_eq
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · intro s
    rw [callPayoff_smul_measure, callPayoff_dirac, gap_self_shift,
      ENNReal.toReal_ofReal BT.mass_nonneg, zero_sub]

end OAI.Geometry.Langlands

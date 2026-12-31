module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.Analysis.NormEstimates.ScopedInstances
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Testing against bounded variation

Integrate an L¹ function against a BV test operator; transfer the derivative
from input primitive to test. Applications both to Lipschitz operators and
to controls in duality with BV coefficients.

We take the variation bound in a convenient form: `dist (A s) (A t) ≤ w t - w s`
for `s ≤ t`. E.g. `w t = C*t` for Lip. No regularity or even measurability
needed as an extra hypothesis.

Freeze A on each subinterval of a partition; error in each integral costs
the variation times the integral of the norm, hence total error arbitrarily
small for sufficiently fine partition. Integration against the frozen values
costs the BV norm of A times the primitive size by summation by parts.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section
namespace BoundedVariation
open scoped FastNormed
open Set _root_.MeasureTheory Filter Topology

variable {w : ℝ → ℝ} {a b C P : ℝ}

/-- A test on an interval, with variation control `w`. -/
@[expose] def VarTest {G : Type*} [PseudoMetricSpace G]
    (a b : ℝ) (w : ℝ → ℝ) (A : ℝ → G) : Prop :=
  ∀ ⦃s⦄, s ∈ Icc a b → ∀ ⦃t⦄, t ∈ Icc a b → s ≤ t → dist (A s) (A t) ≤ w t - w s

namespace VarTest

section
variable {G : Type*} [PseudoMetricSpace G] {A : ℝ → G}
variable (h : VarTest a b w A)
include h

lemma monotoneOn : MonotoneOn w (Icc a b) :=
  fun _ hs _ ht e => sub_nonneg.mp (dist_nonneg.trans (h hs ht e))

lemma dist_le {s t} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (A s) (A t) ≤ dist (w s) (w t) := by
  wlog e : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm (w s)]; exact this ht hs (le_of_not_ge e)
  rw [dist_comm (w s), Real.dist_eq]
  exact (h hs ht e).trans (le_abs_self _)

lemma measurable (hab : a ≤ b) : AEStronglyMeasurable A (volume.restrict (uIoc a b)) := by
  let s := {x | x ∈ Icc a b ∧ ¬ ContinuousWithinAt w (Icc a b) x}
  have hs : s.Countable := h.monotoneOn.countable_not_continuousWithinAt
  have sub : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have c : ContinuousOn A (uIoc a b \ s) := by
    intro x hx
    have hx' : ContinuousWithinAt w (Icc a b) x :=
      not_not.mp fun he => hx.2 ⟨sub hx.1, he⟩
    rw [Metric.continuousWithinAt_iff] at hx' ⊢
    intro ε hε
    obtain ⟨δ, hδ, k⟩ := hx' ε hε
    exact ⟨δ, hδ, fun _ hy he => (h.dist_le (sub hy.1) (sub hx.1)).trans_lt (k (sub hy.1) he)⟩
  rw [← Measure.restrict_congr_set
    (sdiff_ae_eq_self.mpr ((hs.mono inter_subset_right).measure_zero _))]
  exact c.aestronglyMeasurable (measurableSet_uIoc.diff hs.measurableSet)

lemma sub {s t} (hs : a ≤ s) (ht : t ≤ b) : VarTest s t w A :=
  fun _ hx _ hy => h (Icc_subset_Icc hs ht hx) (Icc_subset_Icc hs ht hy)

end

section
variable {G : Type*} [NormedAddCommGroup G] {A : ℝ → G}

lemma of_lip
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖A s - A t‖ ≤ C * |s - t|) :
    VarTest a b (fun t => C * t) A := by
  intro s hs t ht e
  rw [dist_comm, dist_eq_norm, ← mul_sub, ← abs_of_nonneg (sub_nonneg.mpr e)]
  exact h t ht s hs

lemma osc (h : VarTest a b w A) {t} (ht : t ∈ Icc a b) :
    ‖A t - A b‖ ≤ w b - w a := by
  have hab := ht.1.trans ht.2
  rw [← dist_eq_norm]
  exact (h ht (right_mem_Icc.mpr hab) ht.2).trans
    (sub_le_sub le_rfl (h.monotoneOn (left_mem_Icc.mpr hab) ht ht.1))

lemma norm_le (h : VarTest a b w A) {t} (ht : t ∈ Icc a b) :
    ‖A t‖ ≤ ‖A b‖ + (w b - w a) := by
  rw [add_comm]
  exact (norm_le_norm_sub_add (A t) (A b)).trans (add_le_add (h.osc ht) le_rfl)

end

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℝ → E} {A : ℝ → E →L[ℝ] F} (h : VarTest a b w A)
include h

lemma integrable (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => A t (f t)) volume a b := by
  apply (hf.norm.const_mul (‖A b‖ + (w b - w a))).mono_fun'
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((h.measurable hab).prodMk hf.aestronglyMeasurable_restrict_uIoc)
  · rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (A x).le_of_opNorm_le (h.norm_le ⟨hx.1.le, hx.2⟩) _

omit [NormedSpace ℝ F] h in
/-- A local bound on differences can be chained to give a global bound. -/
private lemma chain {H : ℝ → ℝ} {D : ℝ → F} (hab : a ≤ b)
    (hc : ContinuousOn H (Icc a b))
    (step : ∀ ε > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → H t - H s ≤ ε →
      ‖D t - D s‖ ≤ (w t - w s) * (P + ε)) :
    ‖D b - D a‖ ≤ (w b - w a) * P := by
  have ht : ContinuousWithinAt (fun ε => (w b - w a) * (P + ε)) (Ioi 0) 0 := by fun_prop
  rw [← add_zero P]
  refine ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  change 0 < ε at hε
  change _ ≤ (w b - w a) * (P + ε)
  let c r := (Icc a b).domRestrict H ⁻¹' Ioo r (r + ε)
  have cover : univ ⊆ ⋃ r, c r := fun t _ =>
    mem_iUnion.mpr ⟨H t - ε / 2, show H t ∈ Ioo _ _ from
      ⟨sub_lt_self _ (half_pos hε), by linarith only [hε]⟩⟩
  obtain ⟨t, start, mono, ⟨n, stop⟩, fine⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (fun _ => isOpen_Ioo.preimage hc.domRestrict) cover
  rw [← stop n le_rfl]
  clear stop
  induction n with
  | zero => simp [start]
  | succ i ih =>
    obtain ⟨r, good⟩ := fine i
    have le := mono i.le_succ
    have small : H (t (i + 1)) - H (t i) ≤ ε := sub_le_iff_le_add'.mpr <|
      (good (right_mem_Icc.mpr le)).2.le.trans
        (add_le_add_left (good (left_mem_Icc.mpr le)).1.le ε)
    refine (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add (step ε hε _ (t i).property _ (t _).property le small) ih).trans ?_)
    rw [← add_mul, sub_add_sub_cancel]

variable [CompleteSpace E] [CompleteSpace F]
open intervalIntegral

private lemma frozen (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ‖(∫ t in a..b, A t (f t)) - A b (∫ t in a..b, f t)‖ ≤
      (w b - w a) * ∫ t in a..b, ‖f t‖ := by
  rw [← (A b).intervalIntegral_comp_comm hf, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h.integrable hab hf)
      ⟨(A b).integrable_comp hf.1, (A b).integrable_comp hf.2⟩]
  refine norm_integral_le_of_norm_le hab (Eventually.of_forall fun t ht => ?_)
    (hf.norm.const_mul _)
  exact (A t - A b).le_of_opNorm_le (h.osc (Ioc_subset_Icc_self ht)) _

/-- Gain a primitive against BV tests. -/
lemma error (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hp : ∀ t ∈ Icc a b, ‖∫ x in a..t, f x‖ ≤ P) :
    ‖(∫ t in a..b, A t (f t)) - A b (∫ t in a..b, f t)‖ ≤ (w b - w a) * P := by
  let D t := (∫ x in a..t, A x (f x)) - A t (∫ x in a..t, f x)
  have hc := continuousOn_primitive_interval' hf.norm left_mem_uIcc
  rw [uIcc_of_le hab] at hc
  change ‖D b‖ ≤ _
  rw [← sub_zero (D b), ← show D a = 0 by simp [D]]
  apply chain hab hc
  intro ε _ s hs t ht e low
  have start : uIcc a s ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs)
  have stop : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have piece : uIcc s t ⊆ uIcc a b := uIcc_subset_uIcc (Icc_subset_uIcc hs) (Icc_subset_uIcc ht)
  have hi := h.integrable hab hf
  have eq : D t - D s = (A s - A t) (∫ x in a..s, f x) +
      ((∫ x in s..t, A x (f x)) - A t (∫ x in s..t, f x)) := by
    rw [← integral_interval_sub_left (hf.mono_set stop) (hf.mono_set start),
      ← integral_interval_sub_left (hi.mono_set stop) (hi.mono_set start),
      map_sub, sub_apply]
    unfold D
    abel
  rw [integral_interval_sub_left (hf.norm.mono_set stop) (hf.norm.mono_set start)] at low
  have hv : ‖A s - A t‖ ≤ w t - w s := by rw [← dist_eq_norm]; exact h hs ht e
  have hw := (norm_nonneg _).trans hv
  rw [eq, mul_add]
  exact (norm_add_le ..).trans <| add_le_add
    (((A s - A t).le_of_opNorm_le hv _).trans (mul_le_mul_of_nonneg_left (hp s hs) hw))
    (((h.sub hs.1 ht.2).frozen e (hf.mono_set piece)).trans (mul_le_mul_of_nonneg_left low hw))

/-- Test integral is controlled by primitive size times BV cost. -/
lemma bound (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hp : ∀ t ∈ Icc a b, ‖∫ x in a..t, f x‖ ≤ P) :
    ‖∫ t in a..b, A t (f t)‖ ≤ (‖A b‖ + (w b - w a)) * P := by
  rw [add_mul]
  refine (norm_le_norm_add_norm_sub (A b (∫ t in a..b, f t)) _).trans (add_le_add ?_ ?_)
  · exact ((A b).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hp b (right_mem_Icc.mpr hab)) (norm_nonneg _))
  · rw [norm_sub_rev]
    exact h.error hab hf hp

end VarTest
end BoundedVariation

end

end OAI.Analysis

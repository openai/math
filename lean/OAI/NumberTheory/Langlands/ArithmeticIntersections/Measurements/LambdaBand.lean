module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaLow
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# First moment in bands

Plane frequency intensity has finite first moment away from the origin
when restricted to a bounded band of imaginary parts. Hence integrability
there for affine functions and their envelopes.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
open MeasureTheory Filter Set

public lemma Λ_integrableOn_norm_band (s : Set Plane) (hs : 0 ∉ closure s) (M : ℝ)
    (h : ∀ z ∈ s, |z.im| ≤ M) :
    IntegrableOn (fun z => ‖z‖) s (Λ Plane) := by
  obtain ⟨r, hr, hd⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0
    (mem_compl hs)
  have hb : closure s ⊆ {z : Plane | |z.im| ≤ M} :=
    closure_minimal (fun _ hz => h _ hz)
      (isClosed_le Complex.continuous_im.abs continuous_const)
  let g := (Icc (-M) M).indicator (fun _ => (1 + r⁻¹) ^ 2)
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by simp))
  have hx : Integrable (fun x : ℝ => (1 + ‖x‖)^(-(2 : ℝ))) :=
    integrable_one_add_norm (by simp)
  have major : Integrable (fun z : Plane => (1+‖z.re‖)^(-(2 : ℝ)) * g z.im) :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp
      (hx.mul_prod hg).aestronglyMeasurable).mpr (hx.mul_prod hg)
  refine IntegrableOn.mono_set ?_ subset_closure
  rw [Λ_plane,IntegrableOn, restrict_withDensity isClosed_closure.measurableSet,
    integrable_withDensity_iff (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [show ∀ z : Plane, (ENNReal.ofReal (1 / (2 * ‖z‖^3))).toReal = _ from
    fun _ => ENNReal.toReal_ofReal (by positivity)]
  refine major.restrict.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with z hz
  have hrz : r ≤ ‖z‖ := le_of_not_gt fun hlt =>
    hd (Metric.mem_ball.mpr (by rwa [dist_zero_right])) hz
  have hz' := hr.trans_le hrz
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [show g z.im = _ from indicator_of_mem
      (show z.im ∈ Icc (-M) M from abs_le.mp (hb hz)) _,
    Real.rpow_neg (by positivity), Real.rpow_two]
  have hle : 1 + ‖z.re‖ ≤ ‖z‖ * (1 + r⁻¹) := by
    rw [mul_add,mul_one,← div_eq_mul_inv,Real.norm_eq_abs]
    linarith [(one_le_div hr).mpr hrz, Complex.abs_re_le_norm z]
  calc
    _ ≤ ((‖z‖ * (1+r⁻¹)) ^ 2)⁻¹ * (1+r⁻¹)^2 := by
      field_simp
      norm_num
    _ ≤ _ := by gcongr

public lemma Λ_integrableOn_one_band (s : Set Plane) (hs : 0 ∉ closure s) :
    IntegrableOn (fun _ => (1:ℝ)) s (Λ Plane) :=
  integrableOn_const (Λ_lt_top hs).ne

open scoped RealInnerProductSpace in
public lemma Λ_integrableOn_inner_band (s : Set Plane) (hs : 0 ∉ closure s) (M : ℝ)
    (h : ∀ z ∈ s, |z.im| ≤ M) (v : Plane) :
    IntegrableOn (fun z => ⟪v,z⟫) s (Λ Plane) :=
  ((Λ_integrableOn_norm_band s hs M h).const_mul ‖v‖).mono'
    (by fun_prop) (.of_forall fun z => norm_inner_le_norm ..)

open scoped RealInnerProductSpace in
/-- Affine positive part on any bounded band, vanishing near the origin. -/
public lemma Λ_integrableOn_affine_pos_band (s : Set Plane) (M : ℝ)
    (h : ∀ z ∈ s, |z.im| ≤ M) (v : Plane) {b : ℝ} (hb : b < 0) :
    IntegrableOn (fun z => (⟪v,z⟫ + b)⁺) s (Λ Plane) := by
  let t := {z | 0 ≤ ⟪v,z⟫ + b}
  have ht : IsClosed t := isClosed_le continuous_const (by fun_prop)
  have hs : 0 ∉ closure (s ∩ t) := fun h => by
    simpa [t,hb.not_ge] using closure_minimal inter_subset_right ht h
  have hi : IntegrableOn (fun z => (⟪v,z⟫ + b)⁺) (s ∩ t) (Λ Plane) :=
    ((Λ_integrableOn_inner_band _ hs M (fun z hz => h z hz.1) v).add
      (integrableOn_const (Λ_lt_top hs).ne)).pos_part
  have hii : IntegrableOn (t.indicator (fun z => (⟪v,z⟫ + b)⁺)) s (Λ Plane) := by
    rw [IntegrableOn,integrable_indicator_iff ht.measurableSet,
      IntegrableOn,Measure.restrict_restrict ht.measurableSet, inter_comm]
    exact hi
  refine hii.congr (.of_forall fun z => ?_)
  by_cases hz : z ∈ t
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz]
    exact (posPart_eq_zero.mpr (not_le.mp hz).le).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

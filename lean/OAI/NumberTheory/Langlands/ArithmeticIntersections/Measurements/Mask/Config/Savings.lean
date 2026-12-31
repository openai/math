module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Arrears

/-!
# Savings from non-independent upgrades
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Config

open Vertical Filter MeasureTheory

variable {I J W : Type} {r : Config I J W}
open Topology

variable [Fintype J] (r)

/-- Potential integrated over all sensors. -/
def budget [Fintype I] (B : ℝ) : ℝ :=
  ∑ i, ∑ s, r.balance B i s Finset.univ

/-- Amount for independent upgrades. -/
def base [Fintype I] (B : ℝ) : ℝ :=
  ∑ i, ∑ s, ∑ j, (Λ Plane).real (r.band s) * (B - r.d i s j)

/-- Integrand of savings. -/
def gain (i : I) (s : Bool) (B : ℝ) (q : Plane) : ℝ :=
  (∑ j, (B - r.d i s j)) - r.debt B i s Finset.univ q

variable [Nonempty J]

lemma gain_eq (i s B q) :
    r.gain i s B q =
      (∑ j, (min B (r.F i s j q) - r.d i s j)) +
      (min B (r.head i q) - min B (r.low i s q)) := by
  have k (x) : min B x = B + min 0 (x-B) := by rw [add_inf]; simp
  have sum (j) : min B (r.F i s j q) - r.d i s j =
      (B - r.d i s j) + r.due B i s j q := by rw [k, due]; abel
  simp_rw [sum]
  rw [Finset.sum_add_distrib, k, k, gain, debt, worst_univ, worst_empty]
  abel

omit [Nonempty J] in
lemma tax_eq (i s q) :
    r.tax i s q = (∑ j, (r.F i s j q - r.d i s j)) + (r.head i q - r.low i s q) := by
  simp [tax,low, sub_inf, posPart_def, max_comm]

lemma tends_gain (i s q) : Tendsto (fun B => r.gain i s B q) atTop (𝓝 (r.tax i s q)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (r.head i q), eventually_ge_atTop (r.low i s q),
    eventually_all.mpr fun j => eventually_ge_atTop (r.F i s j q)] with B hh hl hj
  rw [gain_eq, tax_eq, min_eq_right hh, min_eq_right hl]
  simp only [min_eq_right (hj _)]

lemma gain_le (i s B q) : r.gain i s B q ≤ r.tax i s q := by
  rw [gain_eq,tax_eq]
  refine add_le_add (Finset.sum_le_sum fun _ _ =>
    sub_le_sub (min_le_right ..) le_rfl) ?_
  rcases le_total (r.low i s q) B with h|h
  · rw [min_eq_right h]
    exact sub_le_sub (min_le_right ..) le_rfl
  · rw [min_eq_left h]
    exact (sub_nonpos.mpr (min_le_left ..)).trans (sub_nonneg.mpr (min_le_left ..))

namespace Valid

variable {r} [Fintype W] (hr : r.Valid)
include hr

lemma gain_nonneg (i s) {B : ℝ} (hB : 0 ≤ B) (q) : 0 ≤ r.gain i s B q := by
  rw [gain_eq]
  refine add_nonneg (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (le_min
    ((hr.d_neg ..).le.trans hB) (hr.le_F ..))) (sub_nonneg.mpr (min_le_min le_rfl (min_le_left ..)))


lemma savings [Fintype I] :
    Tendsto (fun B => r.base B - r.budget B) atTop (𝓝 r.maskFee) := by
  unfold base budget maskFee
  simp only [← Finset.sum_sub_distrib]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun s _ => ?_
  have hi (B : ℝ) : IntegrableOn (r.gain i s B) (r.band s) (Λ Plane) :=
    (hr.int_const ..).sub (hr.int_debt ..)
  have hlim : Tendsto (fun B => ∫ q in r.band s, r.gain i s B q ∂(Λ Plane)) atTop
      (𝓝 (∫ q in r.band s, r.tax i s q ∂(Λ Plane))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun B => (hi B).aestronglyMeasurable)
      ?_ (hr.int_tax i s) (.of_forall (r.tends_gain i s))
    filter_upwards [eventually_ge_atTop 0] with B hB
    refine .of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hr.gain_nonneg i s hB _)]
    exact r.gain_le ..
  refine hlim.congr fun B => ?_
  unfold gain balance
  rw [integral_sub (hr.int_const ..) (hr.int_debt ..), setIntegral_const,
    smul_eq_mul, Finset.mul_sum]

end Valid

end Config

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G

open Set MeasureTheory Filter

/-- Uniform measure on (0,1). -/
def unitIntervalLaw : Measure ℝ := volume.restrict (Ioo 0 1)

/-- Uniform probability law on a finite unit cube. -/
def cube (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => unitIntervalLaw

variable {ι : Type*} [Fintype ι]

instance : IsProbabilityMeasure unitIntervalLaw :=
  ⟨by simp [unitIntervalLaw]⟩

instance : IsProbabilityMeasure (cube ι) := by
  unfold cube
  infer_instance

lemma ae_cube : ∀ᵐ x ∂cube ι, ∀ i, x i ∈ Ioo (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have h : MeasurePreserving (fun x => x i) (cube ι) unitIntervalLaw :=
    measurePreserving_eval _ i
  exact h.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)

lemma integral_unitIntervalLaw (f : ℝ → ℝ) :
    ∫ x, f x ∂unitIntervalLaw = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, unitIntervalLaw, integral_Ioc_eq_integral_Ioo]

lemma cube_integrable {f : (ι → ℝ) → ℝ} (hc : Continuous f) : Integrable f (cube ι) := by
  let t : Set (ι → ℝ) := univ.pi fun _ => Icc 0 1
  have ht : IsCompact t := isCompact_univ_pi fun _ => isCompact_Icc
  have ha : ∀ᵐ x ∂cube ι, x ∈ t := by
    filter_upwards [ae_cube] with x hx
    exact mem_pi.mpr fun i _ => Ioo_subset_Icc_self (hx i)
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact hc.continuousOn.integrableOn_compact ht

lemma cube_integral_pos {f : (ι → ℝ) → ℝ} (hc : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hz : 0 < f 0) :
    0 < ∫ x, f x ∂cube ι := by
  rw [integral_pos_iff_support_of_nonneg hn (cube_integrable hc)]
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hc) 0 hz
  apply lt_of_lt_of_le _ (measure_mono (show Metric.ball 0 r ⊆ Function.support f from
    fun x hx => ne_of_gt (h hx)))
  rw [cube, Measure.pi_ball _ _ hr]
  rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [unitIntervalLaw, Pi.zero_apply, Real.ball_eq_Ioo, zero_add,
      Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioo, Real.volume_Ioo,
      max_eq_right (by linarith), sub_zero]
  positivity

/-- Replacing one coordinate by an independent uniform. -/
lemma cube_update [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun p => Function.update p.1 i p.2)
      ((cube ι).prod unitIntervalLaw) (cube ι) := by
  have hm : Measurable (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) := by
    apply Measurable.of_eval
    intro j
    by_cases e : j = i
    · subst j; simp; exact measurable_snd
    · simp only [Function.update_of_ne e]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, Eq.symm (Measure.pi_eq fun s hs => ?_)⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' univ.pi s =
      (Finset.univ.erase i : Set ι).pi s ×ˢ s i := by
    ext ⟨x,t⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, mem_prod, Finset.mem_coe,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h
      exact ⟨fun j e => by simpa [e] using h j, by simpa using h i⟩
    · rintro ⟨h, ht⟩ j
      by_cases e : j = i
      · subst j; simpa using ht
      · simpa [e] using h j e
  rw [he, Measure.prod_prod, cube, Measure.pi_pi_finset]
  exact Finset.univ.prod_erase_mul _ (Finset.mem_univ i)

lemma cube_integral_update [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (i : ι) (hf : Integrable f (cube ι)) :
    ∫ x, f x ∂cube ι =
      ∫ x, (∫ t in (0:ℝ)..1, f (Function.update x i t)) ∂cube ι := by
  have m := cube_update i
  have I := (m.integrable_comp hf.aestronglyMeasurable).mpr hf
  conv_lhs => rw [← m.map_eq, integral_map m.measurable.aemeasurable
    (by rw [m.map_eq]; exact hf.aestronglyMeasurable)]
  simp_rw [← integral_unitIntervalLaw]
  exact integral_prod _ I

/-- Basic simplex score on the unit cube. -/
def simplexScore (x : ι → ℝ) : ℝ := max (1 - ∑ i, x i) 0

lemma simplexScore_nonneg (x : ι → ℝ) : 0 ≤ simplexScore x := le_max_right _ _

lemma simplexScore_le_one {x : ι → ℝ} (h : ∀ i, 0 ≤ x i) : simplexScore x ≤ 1 :=
  max_le (sub_le_self _ (Finset.sum_nonneg fun i _ => h i)) zero_le_one

@[fun_prop] lemma continuous_simplexScore : Continuous (simplexScore (ι := ι)) := by
  unfold simplexScore; fun_prop

/-- Truncated moment allowing different widths. -/
def weightedCall (w : ι → ℝ) (t : ℝ) : ℝ :=
  ∫ x, max (1 - t - ∑ i, w i * x i) 0 ∂cube ι

variable (D : ℕ)

/-- Cube mean of the simplex score. -/
def mu : ℝ := ∫ x, simplexScore x ∂cube (Fin D)

/-- Cube second moment of the simplex score. -/
def nu : ℝ := ∫ x, (simplexScore x)^2 ∂cube (Fin D)

lemma nu_pos : 0 < nu D := by
  apply cube_integral_pos (by fun_prop) (fun _ => sq_nonneg _)
  simp [simplexScore]

lemma nu_le_mu : nu D ≤ mu D := by
  apply integral_mono_ae (cube_integrable (by fun_prop)) (cube_integrable (by fun_prop))
  filter_upwards [ae_cube] with x hx
  simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right
    (simplexScore_le_one fun i => (hx i).1.le) (simplexScore_nonneg x)

lemma mu_pos : 0 < mu D := (nu_pos D).trans_le (nu_le_mu D)

lemma mu_le_one : mu D ≤ 1 := calc
  _ ≤ ∫ _x, (1:ℝ) ∂cube (Fin D) := by
    apply integral_mono_ae (cube_integrable (by fun_prop)) (integrable_const _)
    filter_upwards [ae_cube] with x hx
    exact simplexScore_le_one fun i => (hx i).1.le
  _ = _ := by simp

lemma nu_le_one : nu D ≤ 1 := (nu_le_mu D).trans (mu_le_one D)

open intervalIntegral in
lemma integral_triangle (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 1) :
    ∫ t in (0:ℝ)..1, max (y - t) 0 = y^2 / 2 := by
  have h : Continuous (fun t => max (y-t) 0) := by fun_prop
  rw [← integral_add_adjacent_intervals
    (h.intervalIntegrable 0 y) (h.intervalIntegrable y 1)]
  have h₁ : ∫ t in (0:ℝ)..y, max (y - t) 0 = ∫ t in (0:ℝ)..y, (y - t) := by
    apply integral_congr
    rw [uIcc_of_le hy0]
    exact fun t ht => max_eq_left (sub_nonneg.mpr ht.2)
  have h₂ : ∫ t in y..1, max (y - t) 0 = ∫ _t in y..1, (0:ℝ) := by
    apply integral_congr
    rw [uIcc_of_le hy]
    exact fun t ht => max_eq_right (sub_nonpos.mpr ht.1)
  rw [h₁, h₂, integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _), integral_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]; ring

lemma simplexScore_update [DecidableEq ι] (x : ι → ℝ) (i : ι) (t : ℝ) (ht : 0 ≤ t) :
    simplexScore (Function.update x i t) =
      max (simplexScore (Function.update x i 0) - t) 0 := by
  have hs (u : ℝ) : (∑ j, Function.update x i u j) =
      u + ∑ j ∈ Finset.univ.erase i, x j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun _ hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 ..
  rw [simplexScore, hs, simplexScore, hs, ← max_sub_sub_right, max_assoc,
    max_eq_right (sub_nonpos.mpr ht)]
  congr 1
  ring

lemma integral_simplexScore_update [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (i : ι) :
    ∫ t in (0:ℝ)..1, simplexScore (Function.update x i t) =
      (simplexScore (Function.update x i 0))^2 / 2 := by
  have hy : simplexScore (Function.update x i 0) ≤ 1 := by
    apply simplexScore_le_one
    intro j
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne e]
      apply hx
  rw [← integral_triangle _ (simplexScore_nonneg _) hy]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => simplexScore_update x i t ht.1

lemma two_mul_mu_eq (i : Fin D) :
    2 * mu D = ∫ x, (simplexScore (Function.update x i 0))^2 ∂cube (Fin D) := by
  rw [mu, cube_integral_update i (cube_integrable continuous_simplexScore), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_cube] with x hx
  rw [integral_simplexScore_update x (fun i => (hx i).1.le)]
  ring

end OAI.NumberTheory.BSD.C04.G

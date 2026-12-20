module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Cube

open Set MeasureTheory

def law : Measure ℝ :=
  Measure.restrict volume (Ioc 0 1)

instance : IsProbabilityMeasure law :=
  ⟨by simp [law, Real.volume_Ioc]⟩

abbrev cube (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => law

variable {ι : Type*} [Fintype ι]

lemma ae_cube (ι : Type*) [Fintype ι] :
    ∀ᵐ x ∂cube ι, ∀ i, x i ∈ Ioc (0 : ℝ) 1 :=
  ae_all_iff.mpr fun _ =>
    Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioc)

lemma integrable_cube {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (cube ι) := by
  let K := Icc (0 : ι → ℝ) 1
  have hae : K ∈ ae (cube ι) :=
    (ae_cube ι).mono fun x hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

private lemma mp_resample [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun p => Function.update p.2 i p.1)
      (law.prod (cube ι)) (cube ι) := by
  let f (p : ℝ × (ι → ℝ)) := Function.update p.2 i p.1
  have mf : Measurable f := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · simpa only [f, h, Function.update_self] using measurable_fst
    · simpa only [f, Function.update_of_ne h] using! (measurable_pi_apply j).comp measurable_snd
  refine ⟨mf, Eq.symm (Measure.pi_eq fun s ms => ?_)⟩
  have pre : f ⁻¹' (univ.pi s) = s i ×ˢ (univ.pi (Function.update s i univ)) := by
    ext p
    simp only [f, mem_preimage, mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases he : j = i
      · simp [he]
      · simpa [he] using h j
    · rintro ⟨h, h'⟩ j
      by_cases he : j = i
      · simpa [he] using h
      · simpa [he] using h' j
  rw [Measure.map_apply mf (MeasurableSet.univ_pi ms), pre, Measure.prod_prod, cube,
    Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    measure_univ, one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

/-- Two orders of Fubini after storage of an unused coordinate. -/
lemma integral_resample [DecidableEq ι] (i : ι)
    {f : (ι → ℝ) → ℝ} (hf : Integrable f (cube ι)) :
    (∫ x, f x ∂cube ι = ∫ y, ∫ x, f (Function.update x i y) ∂cube ι ∂law) ∧
    (∫ x, f x ∂cube ι = ∫ x, ∫ y, f (Function.update x i y) ∂law ∂cube ι) := by
  have hp := mp_resample i
  have hi := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he : ∫ x, f x ∂cube ι =
      ∫ p, f (Function.update p.2 i p.1) ∂(law.prod (cube ι)) := by
    rw [← integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hf.1), hp.map_eq]
  exact ⟨he.trans (integral_prod _ hi), he.trans (integral_prod_symm _ hi)⟩

open intervalIntegral in
private lemma pos_pow_left {r : ℕ} (hr : 0 < r) {a b : ℝ} (ha : a ≤ 0) (hab : a ≤ b) :
    (∫ t in a..b, max t 0 ^ r) = max b 0 ^ (r+1) / (r+1) := by
  have hz (c d : ℝ) (hc : c ≤ d) (hd : d ≤ 0) :
      (∫ t in c..d, max t 0 ^ r) = 0 := by
    have he : (∫ t in c..d, max t 0 ^ r) = ∫ _ in c..d, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hc] at ht
      rw [max_eq_right (ht.2.trans hd), zero_pow hr.ne']
    rw [he, intervalIntegral.integral_zero]
  rcases le_total b 0 with hb|hb
  · rw [hz _ _ hab hb, max_eq_right hb, zero_pow (by omega), zero_div]
  have hi (x y : ℝ) : IntervalIntegrable (fun t => max t 0 ^ r : ℝ → ℝ) volume x y :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have he : (∫ t in (0:ℝ)..b, max t 0 ^ r) = ∫ t in (0:ℝ)..b, t ^ r := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hb] at ht
    rw [max_eq_left ht.1]
  rw [← integral_add_adjacent_intervals (hi a 0) (hi 0 b), hz a 0 ha le_rfl, zero_add,
    he, integral_pow, zero_pow (by omega), sub_zero, max_eq_left hb]

lemma pos_pow_affine {r : ℕ} (hr : 0 < r) {h c : ℝ} (hc : 0 < c) (hh : h ≤ c) :
    (∫ t, max (h - c * t) 0 ^ r ∂law) =
      max h 0 ^ (r+1) / ((r+1) * c) := by
  rw [law, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_mul (fun t => max t 0 ^ r) hc.ne' h,
    mul_one, mul_zero, sub_zero, pos_pow_left hr (sub_nonpos.mpr hh) (sub_le_self h hc.le),
    smul_eq_mul, ← div_div, div_eq_inv_mul _ c]

omit [Fintype ι] in
/-- Simplex score after a strike shift u. -/
def score (s : Finset ι) (c : ι → ℝ) (u : ℝ) (x : ι → ℝ) : ℝ :=
  max (1 - u - ∑ i ∈ s, c i * x i) 0

/-- Simplex moment with exponent r, axes s, coefficients c, strike u. -/
def moment (r : ℕ) (s : Finset ι) (c : ι → ℝ) (u : ℝ) : ℝ :=
  ∫ x, score s c u x ^ r ∂cube ι

variable {r : ℕ} {s : Finset ι} {c : ι → ℝ} {u : ℝ}

lemma integrable_pow :
    Integrable (fun x => score s c u x ^ r) (cube ι) :=
  integrable_cube (by unfold score; fun_prop)

lemma moment_nonneg : 0 ≤ moment r s c u :=
  integral_nonneg fun _ => pow_nonneg (le_max_right ..) _

omit [Fintype ι] in
lemma score_le_one (hc : ∀ i ∈ s, 0 ≤ c i) (hu : 0 ≤ u)
    {x} (hx : ∀ i, 0 ≤ x i) : score s c u x ≤ 1 :=
  max_le ((sub_le_self _ (Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (hx i))).trans
    (sub_le_self _ hu)) zero_le_one

lemma moment_le_one (hc : ∀ i ∈ s, 0 ≤ c i) (hu : 0 ≤ u) :
    moment r s c u ≤ 1 := by
  have hm : moment r s c u ≤ ∫ _, (1 : ℝ) ∂cube ι :=
    integral_mono_ae integrable_pow (integrable_const _) <|
      (ae_cube ι).mono fun _ hx =>
        pow_le_one₀ (le_max_right ..) (score_le_one hc hu fun i => (hx i).1.le)
  simpa using hm

lemma moment_congr {d : ι → ℝ} (h : ∀ i ∈ s, c i = d i) :
    moment r s c u = moment r s d u := by
  unfold moment score
  congr 1; ext x
  rw [Finset.sum_congr rfl (g := fun i => d i * x i) (fun i hi => by rw [h i hi])]

lemma moment_empty :
    moment r (∅ : Finset ι) c u = max (1 - u) 0 ^ r := by simp [moment, score]

lemma moment_zero_coeff :
    moment r s 0 u = max (1 - u) 0 ^ r := by simp [moment, score]

section erase
variable [DecidableEq ι] {i : ι}

omit [Fintype ι] in
lemma score_update (hi : i ∈ s) (x : ι → ℝ) (y : ℝ) :
    score s c u (Function.update x i y) =
      max ((1 - u - ∑ j ∈ s.erase i, c j * x j) - c i * y) 0 := by
  rw [score, ← Finset.add_sum_erase _ _ hi, Function.update_self,
    Finset.sum_congr rfl (g := fun j => c j * x j)
      (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]),
    add_comm, ← sub_sub]

lemma moment_step (hi : i ∈ s) :
    moment r s c u = ∫ y, moment r (s.erase i) c (u + c i * y) ∂law := by
  rw [moment, (integral_resample i integrable_pow).1]
  simp_rw [score_update hi, moment, score]
  simp_rw [sub_sub (1-u), sub_add_eq_sub_sub (1 : ℝ), sub_sub (1-u)]
  simp_rw [add_comm (c i * _)]

lemma moment_peel (hi : i ∈ s) (hr : 0 < r) (hu : 0 ≤ u)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hi' : 1 ≤ c i) :
    moment r s c u =
      moment (r+1) (s.erase i) c u / ((r+1) * c i) := by
  rw [moment, (integral_resample i integrable_pow).2, moment, ← integral_div]
  refine integral_congr_ae <| (ae_cube ι).mono ?_
  intro x hx
  have h : 1 - u - ∑ j ∈ s.erase i, c j * x j ≤ c i :=
    ((sub_le_self _ (Finset.sum_nonneg fun j hj =>
      mul_nonneg (hc j (Finset.mem_of_mem_erase hj)) (hx j).1.le)).trans
        (sub_le_self _ hu)).trans hi'
  simp only [score_update hi]
  exact pos_pow_affine hr (by positivity) h

end erase

lemma moment_scale (i : ι) {d : ι → ℝ} (hi : i ∈ s) (hr : 0 < r) (hu : 0 ≤ u)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hi' : 1 ≤ c i)
    (hd : d i = 1) (h : ∀ j ∈ s, j ≠ i → c j = d j) :
    moment r s c u = moment r s d u / c i := by
  classical
  have hd' : ∀ j ∈ s, 0 ≤ d j := by
    intro j hj
    by_cases he : j = i
    · simp [he, hd]
    · rw [← h j hj he]; exact hc j hj
  rw [moment_peel hi hr hu hc hi', moment_peel hi hr hu hd' hd.ge, hd, mul_one,
    div_div, moment_congr (d := d) (fun j hj =>
      h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))]

lemma moment_exact (hr : 0 < r) (hc : ∀ i ∈ s, 1 ≤ c i) :
    moment r s c 0 = r.factorial / (s.card + r).factorial / (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => simp [moment_empty, Nat.factorial_ne_zero]
  | @insert i s hi ih =>
    have hm : i ∈ insert i s := Finset.mem_insert_self ..
    rw [moment_peel hm hr le_rfl (fun j hj => zero_le_one.trans (hc j hj)) (hc i hm),
        Finset.erase_insert hi,
        ih (by omega) (fun j hj => hc j (Finset.mem_insert_of_mem hj)),
        Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.factorial_succ r,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, show s.card+1+r = s.card+(r+1) by omega]
    rw [mul_div_assoc, mul_div_assoc, mul_div_mul_left _ _ (by positivity),
      div_div _ (∏ j ∈ s, c j), mul_comm _ (c i)]

lemma moment_anti :
    Antitone (moment r s c) := by
  intro u v huv
  refine integral_mono integrable_pow integrable_pow fun x =>
    pow_le_pow_left₀ (le_max_right ..) ?_ _
  unfold score
  gcongr

lemma moment_coeff (d : ι → ℝ) :
    |moment 1 s c u - moment 1 s d u| ≤ ∑ i ∈ s, |c i - d i| := by
  rw [moment, moment, ← integral_sub integrable_pow integrable_pow]
  refine abs_integral_le_integral_abs.trans ?_
  have hm : ∫ x, |score s c u x ^ 1 - score s d u x ^ 1| ∂cube ι ≤
      ∫ _, (∑ i ∈ s, |c i - d i|) ∂cube ι := by
    refine integral_mono_ae (integrable_pow.sub integrable_pow).abs
      (integrable_const _) ((ae_cube ι).mono fun x hx => ?_)
    simp only [pow_one]
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [abs_sub_comm, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_pos (hx i).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx i).2
  simpa using hm

end OAI.NumberTheory.BSD.RADCOM.Find.Cube

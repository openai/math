module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Blaschke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Vertical
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Average

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1


namespace Interpolation

open Set

@[expose] public section
/-- The chain of rectangular cluster contours for nodes `m`. -/
structure Boxes (a b : ℝ) (m : ℝ → ℕ) (M : ℕ) where
  pos : 0 < a
  le : a ≤ b
  h : ℤ → ℝ
  bound (n : ℤ) : h n ∈ Icc (n:ℝ) (n + 1/2)
  lower n : ∀ z ∈ rectBoundary (-(a/2)) (a/2) (h n) (h (n+1)), (W n ^ M)⁻¹ ≤ ‖blaschke m b z‖
  unique y : m y ≠ 0 → ∃! n, y ∈ Ioo (h n) (h (n+1))
  free n : m (h n) = 0
end

namespace Contours

open MeasureTheory Filter Topology Real Set

def penalty := (Icc (-1) 1).indicator (fun x => -log x)

def loss (b x : ℝ) := log (1 + poleCost b / x^2)

lemma penalty_nonneg (x : ℝ) : 0 ≤ penalty x :=
  indicator_nonneg (fun y hy => neg_nonneg.mpr (by
    rw [← log_abs]
    exact log_nonpos (abs_nonneg _) (abs_le.mpr hy))) x

lemma integrable_penalty : Integrable penalty :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr
      intervalIntegral.intervalIntegrable_log'.1).neg)

lemma loss_le {b : ℝ} (hb : 0 < b) (x : ℝ) :
    loss b x ≤ 9 * poleCost b / W x ^ 2 + 2 * penalty x := by
  have hp := poleCost_pos hb.le
  have h := penalty_nonneg x
  by_cases hx : x = 0
  · rw [loss, hx, zero_pow (by decide), div_zero, add_zero, log_one]
    subst x
    positivity
  have hxp := sq_pos_of_ne_zero hx
  rcases le_total 1 |x| with hx' | hx'
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ 1 + poleCost b / x^2 - 1 := log_le_sub_one_of_pos (by positivity)
      _ ≤ _ := by
        rw [add_sub_cancel_left, div_le_div_iff₀ hxp (by positivity), mul_comm 9, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hp.le
        unfold W
        nlinarith [sq_abs x]

  · rw [loss, one_add_div hxp.ne', log_div (by positivity) hxp.ne', log_pow,
      penalty, indicator_of_mem (show x ∈ Icc (-1) 1 from abs_le.mp hx'), mul_neg, ← sub_eq_add_neg]
    norm_num
    have hs : x^2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    calc
      log _ ≤ x^2 + poleCost b - 1 := log_le_sub_one_of_pos (by positivity)
      _ ≤ poleCost b := by linarith
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity), mul_comm 9]
        exact mul_le_mul_of_nonneg_left (by unfold W; nlinarith [abs_nonneg x]) hp.le

def total : ℝ := ∫ x, penalty x

lemma total_nonneg : 0 ≤ total := integral_nonneg penalty_nonneg

variable {m : ℝ → ℕ} {D b d : ℝ}

/-- The sum of local singularities can be made small by averaging. -/
lemma choose_penalty (hm : LogSparse m D) (hd : 0 < d) (hd' : d ≤ 1) (t : ℝ) :
    ∃ x ∈ Icc t (t+d), m x = 0 ∧ ∀ s : Finset ℝ,
      ∑ y ∈ s, (m y : ℝ) * penalty (x-y) ≤
      d⁻¹ * total * 16 * (LogSparse.kernelC * D * log (W t)) := by
  let w := (hm.finite t 2).toFinset
  let f (x : ℝ) := ∑ y ∈ w, (m y : ℝ) * penalty (x-y)
  have hi (y : ℝ) : Integrable (fun x => (m y : ℝ) * penalty (x-y)) :=
    (integrable_penalty.comp_sub_right y).const_mul _
  have hf : Integrable f := integrable_finsetSum _ (fun _ _ => hi _)
  have hnn (x : ℝ) : 0 ≤ f x := Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (by positivity) (penalty_nonneg _))
  let S := Icc t (t+d) \ {x | m x ≠ 0}
  have hS : volume S = ENNReal.ofReal d := by
    unfold S
    rw [measure_sdiff_null (hm.countable.measure_zero volume),
      Real.volume_Icc, add_sub_cancel_left]
  obtain ⟨x,⟨hx,hx'⟩,h⟩ := exists_le_setAverage (s := S) (by rw [hS]; positivity)
    (by rw [hS]; exact ENNReal.ofReal_ne_top) hf.integrableOn

  rw [setAverage_eq, Measure.real, hS, ENNReal.toReal_ofReal hd.le, smul_eq_mul] at h
  refine ⟨x,hx,not_not.mp hx',fun s => ?_⟩
  have hoff (y : ℝ) (hy : y ∉ w) : (m y : ℝ) * penalty (x-y) = 0 := by
    by_cases hy' : m y = 0
    · simp [hy']
    · rw [penalty, indicator_of_notMem, mul_zero]
      intro hc
      exact hy ((Set.Finite.mem_toFinset _).mpr ⟨hy',abs_le.mpr
        ⟨by linarith [hx.2,hc.1],by linarith [hx.1,hc.2]⟩⟩)
  calc
    _ ≤ ∑ y ∈ s ∪ w, (m y : ℝ) * penalty (x-y) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => mul_nonneg (by positivity) (penalty_nonneg _))
    _ = f x := (Finset.sum_subset Finset.subset_union_right (fun y _ => hoff y)).symm
    _ ≤ d⁻¹ * ∫ x, f x := h.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hf (.of_forall hnn)) (by positivity))
    _ = d⁻¹ * total * ∑ y ∈ w, (m y : ℝ) := by
      simp only [f, integral_finsetSum w (fun y _ => hi y), integral_const_mul,
        integral_sub_right_eq_self, ← Finset.sum_mul, total]
      ring

    _ ≤ _ := by
      rw [mul_assoc _ 16]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) total_nonneg)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm.sum_kernel t w) (by norm_num))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have h' : |t-y| ≤ 2 := ((Set.Finite.mem_toFinset _).mp hy).2
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm 16]
      exact mul_le_mul_of_nonneg_left
        (by unfold W; nlinarith [abs_nonneg (t-y)]) (by positivity)

def heightCost (b d D : ℝ) :=
  (18 * poleCost b + 32 * d⁻¹ * total) * (LogSparse.kernelC * D)

lemma heightCost_pos (hb : 0 < b) (hd : 0 < d) (hD : 0 < D) : 0 < heightCost b d D := by
  unfold heightCost
  have := LogSparse.kernelC_pos
  have := poleCost_pos hb.le
  have := total_nonneg
  positivity

lemma log_compare {s t : ℝ} (h : W s ≤ 2 * W t) : log (W s) ≤ 2 * log (W t) := by
  rw [two_mul, ← log_mul (W_pos _).ne' (W_pos _).ne']
  exact Real.log_le_log (W_pos _) (h.trans (mul_le_mul_of_nonneg_right
    (by simp [W]) (W_pos _).le))

lemma choose_height (hm : LogSparse m D) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ 1) (t : ℝ) :
    ∃ x ∈ Icc t (t+d), m x = 0 ∧ ∀ s : Finset ℝ,
      ∑ y ∈ s, (m y : ℝ) * loss b (x-y) ≤ heightCost b d D * log (W t) := by
  obtain ⟨x,hx,hx',h⟩ := choose_penalty hm hd hd' t
  have hl := log_compare (s := x) (t := t) (W_close (abs_le.mpr
    ⟨by linarith [hx.1],by linarith [hx.2]⟩))
  have hp := poleCost_pos hb.le
  refine ⟨x,hx,hx',fun s => ?_⟩

  calc
    _ ≤ 9 * poleCost b * (∑ y ∈ s, (m y : ℝ) / W (x-y)^2) +
        2 * ∑ y ∈ s, (m y : ℝ) * penalty (x-y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      exact (mul_le_mul_of_nonneg_left (loss_le hb _) (Nat.cast_nonneg _)).trans_eq (by ring)
    _ ≤ _ := (add_le_add
      (mul_le_mul_of_nonneg_left ((hm.sum_kernel x s).trans (mul_le_mul_of_nonneg_left hl
          (mul_nonneg LogSparse.kernelC_pos.le hm.pos.le))) (by positivity))
      (mul_le_mul_of_nonneg_left (h s) (by norm_num))).trans_eq (by unfold heightCost; ring)

variable {z : ℂ} {y a : ℝ}

lemma factor_lower (hb : 0 < b) {x : ℝ} (hz : |z.re| < b + 2)
    (hx : x ≠ y) (hd : |x-y| ≤ ‖z - iy y‖) :
    exp (-loss b (x-y)) ≤ ‖factor b y z‖ := by
  have hxp := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hne : z ≠ iy y :=
    sub_ne_zero.mp (norm_pos_iff.mp (hxp.trans_le hd))
  rw [exp_neg, inv_le_comm₀ (by positivity) (norm_pos_iff.mpr (factor_ne hb.le hz.le hne))]
  have hp := poleCost_pos hb.le

  rw [loss, exp_log (by positivity), ← sq_abs (x-y)]
  exact (factor_inv_le hb.le hz.le hne).trans (add_le_add_right
    (div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_left₀ hxp.le hd _)) _)

lemma lower (hm : LogSparse m D) (hb : 0 < b) (hz : |z.re| < b + 2)
    {M : ℕ} {t : ℝ} (f : ℝ → ℝ)
    (hf : ∀ y, m y ≠ 0 → exp (-f y) ≤ ‖factor b y z‖)
    (hs : ∀ s : Finset ℝ, ∑ y ∈ s, (m y : ℝ) * f y ≤ M * log (W t)) :
    (W t ^ M)⁻¹ ≤ ‖blaschke m b z‖ := by
  rw [← exp_log (pow_pos (W_pos _) M), ← exp_neg, log_pow]
  refine ge_of_tendsto' (Tendsto.norm (Blaschke.hasProd hm hb.le hz.le)) fun s => ?_
  refine (Real.exp_le_exp.mpr (neg_le_neg (hs s))).trans ?_
  rw [← Finset.sum_neg_distrib, Real.exp_sum, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun y _ => ?_
  rw [← mul_neg, Real.exp_nat_mul, norm_pow]
  by_cases hy : m y = 0
  · simp [hy]
  exact pow_le_pow_left₀ (exp_pos _).le (hf y hy) _

def wallCost (a b : ℝ) := poleCost b * (1+4/a)^2

lemma wall (ha : 0 < a) (hb : 0 < b) (hz : |z.re| < b + 2) (hw : |z.re| = a/2) (y : ℝ) :
    exp (-(wallCost a b / W (z.im-y)^2)) ≤ ‖factor b y z‖ := by
  have hd : a/2 ≤ ‖z - iy y‖ := by
    rw [← hw]
    simpa using Complex.abs_re_le_norm (z - iy y)
  have hp := (by positivity : 0 < a/2).trans_le hd
  have hne := sub_ne_zero.mp (norm_pos_iff.mp hp)
  rw [exp_neg, inv_le_comm₀ (by positivity) (norm_pos_iff.mpr (factor_ne hb.le hz.le hne))]
  refine (factor_inv_le hb.le hz.le hne).trans ?_
  rw [add_comm]
  refine (add_le_add_left ?_ _).trans (Real.add_one_le_exp _)
  rw [div_le_div_iff₀ (by positivity) (by positivity), wallCost, mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (W_pos _).le ?_ 2) (poleCost_pos hb.le).le
  have hi : |z.im-y| ≤ ‖z - iy y‖ := by simpa using Complex.abs_im_le_norm (z - iy y)
  unfold W
  have ht : 2 ≤ 4/a * ‖z - iy y‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
  linarith

lemma unique_interval {h : ℤ → ℝ}
    (hx : ∀ n : ℤ, h n ∈ Icc (n:ℝ) (n+1/2))
    (y : ℝ) (hy : ∀ n, y ≠ h n) :
    ∃! n, y ∈ Ioo (h n) (h (n+1)) := by
  have hf (i j : ℤ) (hij : i < j) : h i < h j := by
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast (by omega : i+1 ≤ j)
    nlinarith [(hx i).2, (hx j).1]
  have hm := (show StrictMono h from fun _ _ => hf _ _).monotone
  obtain ⟨n,hn⟩ : ∃ n, y ∈ Ioo (h n) (h (n+1)) := by
    let n := ⌊y⌋
    rcases lt_or_gt_of_ne (hy n) with he | he
    · refine ⟨n-1, ?_, by simpa⟩
      have hi : (n:ℝ) ≤ y := Int.floor_le _
      have hx' := (hx (n-1)).2
      push_cast at hx'
      linarith
    · refine ⟨n, he, lt_of_lt_of_le ?_ (hx (n+1)).1⟩
      push_cast
      exact Int.lt_floor_add_one _

  refine ⟨n,hn,fun i hi => ?_⟩
  rcases lt_trichotomy i n with h|h|h
  · exact (not_lt_of_ge (hm (show i+1 ≤ n by omega)) (hn.1.trans hi.2)).elim
  · exact h
  · exact (not_lt_of_ge (hm (show n+1 ≤ i by omega)) (hi.1.trans hn.2)).elim

end Contours

open Contours Real Set

public theorem choose_boxes {a b D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hD : 0 < D) :
    ∃ M : ℕ, ∀ m, LogSparse m D → Nonempty (Boxes a b m M) := by
  have hb := ha.trans_le hab
  let C := heightCost b (1/2) D
  have hC : 0 < C := heightCost_pos hb (by norm_num) hD
  obtain ⟨M,hM⟩ := exists_nat_gt (max (C*2) (wallCost a b * (LogSparse.kernelC * D) * 2))
  rw [max_lt_iff] at hM
  refine ⟨M,fun m hm => ?_⟩
  choose h hx hm' hl using fun n : ℤ => choose_height hm hb
    (by norm_num : (0:ℝ)<1/2) (by norm_num) n
  refine ⟨⟨ha,hab,h,hx,?_,fun y hy =>
    unique_interval hx y (by rintro n rfl; exact hy (hm' n)),hm'⟩⟩
  intro n z hz
  obtain ⟨h₁,h₂⟩ := hx n
  obtain ⟨h₃,h₄⟩ := hx (n+1)
  push_cast at h₃ h₄
  obtain ⟨hr,hlow,hup⟩ := rectBoundary_subset (by linarith) (by linarith) hz
  have hz' : |z.re| < b+2 := (abs_le.mpr hr).trans_lt (by linarith)
  rcases hz with ⟨-,he⟩ | ⟨he,-⟩
  · obtain ⟨j,hj,hj'⟩ : ∃ j : ℤ, z.im = h j ∧ |(j:ℝ)-n| ≤ 2 := by
      rcases (show z.im = _ ∨ z.im = _ from he) with e|e <;> exact ⟨_,e,by push_cast; norm_num⟩
    refine lower hm hb hz' (fun y => loss b (h j - y)) (fun y hy =>
      factor_lower hb hz' (by rintro rfl; exact hy (hm' j)) ?_) ?_
    · rw [← hj]
      simpa using Complex.abs_im_le_norm (z - iy y)
    intro s
    refine (hl j s).trans ((mul_le_mul_of_nonneg_left
      (log_compare (W_close hj')) hC.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hM.1.le (log_W_pos _).le
  · have hw : |z.re| = a/2 := by
      rcases (show z.re = _ ∨ z.re = _ from he) with e|e <;>
        simp [e, abs_of_pos (half_pos ha)]
    have hp : 0 ≤ wallCost a b := mul_nonneg (poleCost_pos hb.le).le (sq_nonneg _)
    refine lower hm hb hz' (fun y => wallCost a b / W (z.im-y)^2)
      (fun y _ => wall ha hb hz' hw y) ?_
    intro s
    have hi : |z.im-n| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ = wallCost a b * ∑ y ∈ s, (m y : ℝ) / W (z.im-y)^2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left ((hm.sum_kernel z.im s).trans
          (mul_le_mul_of_nonneg_left (log_compare (W_close hi))
            (mul_nonneg LogSparse.kernelC_pos.le hD.le))) hp).trans ?_
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hM.2.le (log_W_pos _).le

end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

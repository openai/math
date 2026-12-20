module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Moments
import Mathlib.Order.Interval.Set.Union
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Right-endpoint simplex moments -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

open scoped BigOperators
open Set MeasureTheory

variable {k : ℕ}

private def bin (j : Fin k) : Set ℝ := Ioc (j.val / (k : ℝ)) ((j.val + 1) / (k : ℝ))

private lemma bin_mass (j : Fin k) :
    (Cube.law (bin j)).toReal = (k : ℝ)⁻¹ := by
  have hk : (0 : ℝ) < k := by exact_mod_cast j.pos
  have hs : bin j ⊆ Ioc 0 1 :=
    Ioc_subset_Ioc (by positivity) ((div_le_one hk).mpr (by exact_mod_cast j.isLt))
  rw [Cube.law, Measure.restrict_apply (show MeasurableSet (bin j) from measurableSet_Ioc),
    inter_eq_self_of_subset_left hs, bin, Real.volume_Ioc, add_div, add_sub_cancel_left,
    one_div, ENNReal.toReal_ofReal (by positivity)]

private lemma bin_cover (hk : 0 < k) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ∃ j : Fin k, t ∈ bin j := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  obtain ⟨i, hi, ht'⟩ := mem_iUnion₂.mp
    (Ioc_subset_biUnion_Ioc k (fun n => n / (k : ℝ)) (show t ∈ _ from by simpa [hk'] using ht))
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, by simpa [bin] using ht'⟩

private lemma pow_bound (a b C : ℝ) (r : ℕ)
    (ha : a ≤ 1) (hb : b ≤ 1) (h : |a - b| ≤ C) :
    max a 0 ^ r - max b 0 ^ r ≤ C * r := by
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le ..).trans ?_)
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) ?_)).trans (mul_le_mul_of_nonneg_right
      ((abs_max_sub_max_le_abs ..).trans h) (by positivity))
  rw [abs_of_nonneg (le_max_right _ 0), abs_of_nonneg (le_max_right _ 0)]
  exact max_le (max_le ha zero_le_one) (max_le hb zero_le_one)

public theorem discrete_lower (ι : Type*) [Fintype ι] [DecidableEq ι]
    (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (r.factorial : ℝ) / (Fintype.card ι + r).factorial - r * Fintype.card ι / k ≤
      𝔼 j : ι → Fin k, max (1 - ∑ i, ((j i).val + 1 : ℝ) / k) 0 ^ r := by
  let c : ι → ℝ := fun _ => 1
  let f (j : ι → Fin k) := max (1 - ∑ i, ((j i).val + 1 : ℝ) / k) 0 ^ r
  let cell (j : ι → Fin k) := univ.pi (fun i => bin (j i))
  have meas (j) : MeasurableSet (cell j) :=
    .univ_pi fun _ => measurableSet_Ioc
  have mass (j) : (Cube.cube ι).real (cell j) = (Fintype.card (ι → Fin k) : ℝ)⁻¹ := by
    simp [Measure.real, Cube.cube, cell, Measure.pi_pi, ENNReal.toReal_prod,
      bin_mass]
  let g j := (cell j).indicator (fun _ => f j)
  have ig j : Integrable (g j) (Cube.cube ι) :=
    (integrable_const _).indicator (meas j)
  have eg j : ∫ x, g j x ∂Cube.cube ι = f j / Fintype.card (ι → Fin k) := by
    rw [integral_indicator_const _ (meas j), mass, smul_eq_mul, div_eq_inv_mul]
  have bd :
      (∫ x, Cube.score Finset.univ c 0 x ^ r - r * Fintype.card ι / k ∂Cube.cube ι)
        ≤ ∫ x, ∑ j, g j x ∂Cube.cube ι := by
    refine integral_mono_ae (Cube.integrable_pow.sub (integrable_const _))
      (integrable_finsetSum _ fun j _ => ig j) ?_
    filter_upwards [Cube.ae_cube ι] with x hx
    choose j hj using fun i => bin_cover hk (hx i)
    have ge (l) : 0 ≤ g l x :=
      indicator_nonneg (fun _ _ => pow_nonneg (le_max_right ..) _) _
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => g l x)
      (fun l _ => ge l) (Finset.mem_univ j))
    have hj' : x ∈ cell j := fun i _ => hj i
    simp only [g, f, indicator_of_mem hj', Cube.score, c, sub_zero, one_mul]
    rw [sub_le_comm, mul_div_assoc, mul_comm]
    apply pow_bound
    · exact sub_le_self _ (Finset.sum_nonneg fun i _ => (hx i).1.le)
    · exact sub_le_self _ (Finset.sum_nonneg fun _ _ => by positivity)
    · rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      have : (Fintype.card ι : ℝ) / k = ∑ _ : ι, (1 : ℝ) / k := by simp [div_eq_mul_inv]
      rw [this]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (hj i).2), sub_le_comm, add_div, add_sub_cancel_right]
      exact (hj i).1.le
  rw [integral_sub Cube.integrable_pow (integrable_const _), integral_const,
    ← Cube.moment, Cube.moment_exact hr (fun _ _ => le_refl 1),
    integral_finsetSum _ fun j _ => ig j] at bd
  rw [Finset.expect_eq_sum_div_card]
  simp_rw [eg, ← Finset.sum_div] at bd
  simpa [c] using bd

end OAI.NumberTheory.BSD.RADCOM.Find

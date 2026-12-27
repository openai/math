module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# Taylor series as formal power series
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp

open scoped PowerSeries
open Filter Topology

def taylor (z : ℂ) (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  .mk fun n => iteratedDeriv n f z / n.factorial

variable {z : ℂ} {f g : ℂ → ℂ}

lemma coeff_taylor (z : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    (taylor z f).coeff n = iteratedDeriv n f z / n.factorial := PowerSeries.coeff_mk ..

@[simp] lemma constantCoeff_taylor (z : ℂ) (f : ℂ → ℂ) :
    (taylor z f).constantCoeff = f z := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylor]

lemma taylor_congr (h : f =ᶠ[𝓝 z] g) : taylor z f = taylor z g := by
  ext
  rw [coeff_taylor, coeff_taylor, h.iteratedDeriv_eq]

@[simp] lemma taylor_const (z c : ℂ) : taylor z (fun _ => c) = PowerSeries.C c := by
  ext n
  rw [coeff_taylor, iteratedDeriv_const, PowerSeries.coeff_C]
  by_cases hn : n = 0 <;> simp [hn]

@[simp] lemma taylor_zero (z : ℂ) : taylor z 0 = 0 := (taylor_const _ _).trans (map_zero _)
@[simp] lemma taylor_one (z : ℂ) : taylor z 1 = 1 := (taylor_const _ _).trans (map_one _)

lemma taylor_add (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    taylor z (f + g) = taylor z f + taylor z g := by
  ext
  rw [map_add, coeff_taylor, coeff_taylor, coeff_taylor,
    iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]

private lemma fac_ne (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero n

lemma taylor_mul (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    taylor z (f * g) = taylor z f * taylor z g := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (taylor z f).coeff i * (taylor z g).coeff j), coeff_taylor,
    iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_taylor, coeff_taylor]
  have h := Nat.choose_mul_factorial_mul_factorial
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [div_mul_div_comm, div_eq_div_iff (fac_ne _) (mul_ne_zero (fac_ne _) (fac_ne _))]
  rw [← h, Nat.cast_mul, Nat.cast_mul]
  ring

lemma taylor_pow (hf : AnalyticAt ℂ f z) (n : ℕ) : taylor z (f ^ n) = taylor z f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, taylor_mul (hf.pow n) hf, ih, pow_succ]

lemma taylor_sum {ι : Type*} {s : Finset ι} {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, AnalyticAt ℂ (F i) z) :
    taylor z (∑ i ∈ s, F i) = ∑ i ∈ s, taylor z (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h' (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylor_add (h i (by simp)) (s.analyticAt_sum h'), ih h']

lemma taylor_id (z : ℂ) : taylor z id = PowerSeries.C z + PowerSeries.X := by
  ext n
  rw [map_add, coeff_taylor, iteratedDeriv_id, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases n with _ | (_ | n) <;> simp

lemma order_taylor (hf : AnalyticAt ℂ f z) :
    (taylor z f).order = analyticOrderAt f z := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  constructor
  · intro h i hi
    have := PowerSeries.coeff_of_lt_order i (lt_of_lt_of_le (by exact_mod_cast hi) h)
    simpa [coeff_taylor, Nat.factorial_ne_zero] using this
  · exact fun h => PowerSeries.nat_le_order _ _ fun i hi => by simp [coeff_taylor,h i hi]

lemma norm_coeff_taylor {r B : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall z r))
    (hb : ∀ x ∈ Metric.closedBall z r, ‖f x‖ ≤ B)
    (n : ℕ) :
    ‖(taylor z f).coeff n‖ ≤ B / r ^ n := by
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl)
    (fun x hx => hb x (Metric.sphere_subset_closedBall hx))
  rw [coeff_taylor, norm_div, Complex.norm_natCast,
    div_le_iff₀' (by exact_mod_cast Nat.factorial_pos n)]
  exact (mul_div_assoc _ _ _).le.trans' this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp

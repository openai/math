module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus.Euler

/-!
# Budget for truncation (row error)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus
open Page FP Filter Real Topology

lemma error_zero {a : ℕ} (ha : 0 < a) (j : ℕ) :
    Tendsto (error a j) atTop (𝓝 0) := by
  let b : ℝ := a - 1/2
  have hb : 0 < b := by
    have : (1:ℝ) ≤ a := by exact_mod_cast ha
    unfold b
    linarith
  have term (c : ℝ) (i : ℕ) :
      Tendsto (fun x : ℕ => c * (log x ^ i / (x:ℝ)^b)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_natCast_mul,rpow_natCast,mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop i hb).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul c
  let c (i : ℕ) := 2 * ((a:ℝ)^j / b^(j+1)) * b^i / i.factorial
  have s := tendsto_finsetSum (Finset.range (j+1)) (fun i _ => term (c i) i)
  simp only [Finset.sum_const_zero] at s
  apply s.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold error
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold c b
  rw [rpow_sub (by positivity : (0:ℝ) < x),rpow_natCast,← sqrt_eq_rpow,
    div_div_eq_mul_div,mul_pow (_ - _) _]
  ring

variable {α : Type} [Code α] {a j x : α → ℕ}

@[fun_prop] lemma error_CR (ha : R a) (hj : R j) (hx : R x) :
    CR (fun u => error (a u) (j u) (x u)) := by
  have i : CR (fun u => ((a u:ℝ)-1/2)⁻¹) := by
    apply CR.inv
    · with_reducible_and_instances fun_prop
    · intro u
      rcases (a u).eq_zero_or_pos with e|e
      · rw [e]
        norm_num
      · have : (1:ℝ) ≤ a u := by exact_mod_cast e
        linarith
  unfold error
  dsimp only
  with_reducible_and_instances fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Abacus

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Cylinder cone identification

Describe the image of a (possibly enlarged) interior tube by
a threshold in the normalized time coordinate `y 0 / len y`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Cyl

noncomputable section

/-- Threshold in normalized time coordinate at interior radius near 1. -/
@[expose] public def sill (r : ℝ) := (Real.sqrt (1 + (1.5 - r) ^ 2))⁻¹

public theorem sill_one : sill 1 ∈ Set.Ioo (0 : ℝ) 0.96 := /-impl-/ by
  unfold sill
  refine ⟨by positivity, ?_⟩
  rw [← one_div, div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ (by norm_num),
    Real.lt_sqrt (by norm_num)]
  norm_num

public theorem sill_strict' : StrictMonoOn sill (Set.Ico 1 1.5) := /-impl-/ by
  intro x _ y hy h
  have p := sub_pos.mpr hy.2
  rw [sill, sill, ← one_div, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) (Real.sqrt_lt_sqrt (by positivity)
    (add_lt_add_right (pow_lt_pow_left₀ (sub_lt_sub_left h _) p.le (by decide)) _))

-- begin internal

theorem cone_iff {d : ℝ} (hd : 0 < d) (y : X 4) :
    y 0 ≤ d⁻¹ * rad y ↔ y 0 ≤ (Real.sqrt (1 + d ^ 2))⁻¹ * len y := by
  have p : 0 < Real.sqrt (1 + d ^ 2) := by positivity
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, le_div_iff₀ hd, le_div_iff₀ p]
  rcases le_total (y 0) 0 with h | h
  · exact iff_of_true ((mul_nonpos_of_nonpos_of_nonneg h hd.le).trans (len_nonneg _))
      ((mul_nonpos_of_nonpos_of_nonneg h p.le).trans (len_nonneg _))
  · unfold rad
    rw [← sq_le_sq₀ (mul_nonneg h hd.le) (len_nonneg _),
        ← sq_le_sq₀ (mul_nonneg h p.le) (len_nonneg _)]
    rw [X.len_sq_tail y, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      mul_add, mul_one, add_le_add_iff_left]

-- end internal

/-- The interior tube maps onto the region up to `sill r`. -/
public theorem pun_tube' {r : ℝ} (hr : r ∈ Set.Ico (1 : ℝ) 1.5) :
    pun .inner '' tube r = {y | y ≠ 0 ∧ y 0 ≤ sill r * len y} := /-impl-/ by
  ext y
  rw [Set.mem_ofPred]
  by_cases h : y = 0
  · subst y
    exact iff_of_false (fun ⟨x, _, e⟩ => pun_ne_zero .inner x e) (fun hy => hy.1 rfl)
  have u := hr.2
  have d : (0.9 : ℝ) ≤ r := le_trans (by norm_num) hr.1
  rw [pun_inner_image h ⟨zero_lt_one.trans_le hr.1, u⟩, and_iff_right h, ratio_upper d]
  exact cone_iff (sub_pos.mpr u) y

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

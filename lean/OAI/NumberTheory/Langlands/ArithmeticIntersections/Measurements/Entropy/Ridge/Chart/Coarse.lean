module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Charts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Charge
import Mathlib.Data.Finset.Max

/-!
# Coarse horizontal grid

For large J and fixed coarse fineness H, use the grid comparison sending
j to floor(j H / J). It loses little in radii and in nonnegative sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Chart

open Filter Finset
open Real (log)
open scoped Topology


variable {J H : ℕ}

/-- Coarse grid control. -/
structure Near (T : Chart J) : Prop where
  lower {j} (hj : j < J) : alpha T.H (T.g j) ≤ alpha J j
  sums (f : ℕ → ℝ) (hf : ∀ k, k < T.H → 0 ≤ f k) :
    ∑ j ∈ range J, f (T.g j) ≤ T.m * J / T.H * ∑ k ∈ range T.H, f k

private theorem radius_le (hJ : 0 < J) (hH : 0 < H) {j k}
    (h : k * J ≤ j * H) : alpha H k ≤ alpha J j := by
  unfold alpha
  rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Real.log_pos one_lt_two).le

private theorem cards (hJ : 0 < J) (s : Finset ℕ) (k)
    (h : ∀ j ∈ s, j * H / J = k) : s.card * H ≤ J + H := by
  obtain he | he := s.eq_empty_or_nonempty
  · simp [he]
  let a := s.min' he
  let b := s.max' he
  have ha : k * J ≤ a * H := (Nat.le_div_iff_mul_le hJ).mp
    (h _ (s.min'_mem he)).ge
  have hb : b * H < (k + 1) * J := (Nat.div_lt_iff_lt_mul hJ).mp
    (lt_of_eq_of_lt (h _ (s.max'_mem he)) (Nat.lt_succ_self _))
  have hc : s.card ≤ (Icc a b).card :=
    card_le_card fun j hj => mem_Icc.mpr ⟨min'_le _ _ hj, le_max' _ _ hj⟩
  rw [Nat.card_Icc] at hc
  have hab : a ≤ b := min'_le _ _ (s.max'_mem he)
  have hd := Nat.mul_le_mul_right H (show s.card + a ≤ b + 1 by omega)
  rw [add_mul, add_mul, one_mul] at hd
  rw [add_mul, one_mul] at hb
  omega

private theorem coarse (m : ℝ) (hJ : 0 < J) (hH : 0 < H)
    (hm : alpha H 1 ≤ m) (hcost : (J : ℝ) + H ≤ m * J) :
    ∃ T : Chart J, T.H = H ∧ T.m = m ∧ T.Near := by
  let g (j : ℕ) := j * H / J
  let T : Chart J := {
    H
    m
    g
    pos := hH
    one_le := (one_le_alpha ..).trans hm
    first := fun hj => (Nat.div_lt_iff_lt_mul hJ).mpr
      ((Nat.mul_lt_mul_of_pos_right hj hH).trans_eq (mul_comm ..))
    starts := by
      intro j hj
      have h := radius_le hH hJ
        ((Nat.div_lt_iff_lt_mul hJ).mp (Nat.lt_succ_self (g j))).le
      have eq : alpha H (g j + 1) = alpha H 1 * alpha H (g j) := by
        unfold alpha
        rw [← Real.exp_add]
        push_cast
        congr 1
        ring
      exact (h.trans_eq eq).trans (mul_le_mul_of_nonneg_right hm (alpha_pos ..).le)
  }
  refine ⟨T, rfl, rfl, fun hj => radius_le hJ hH (Nat.div_mul_le_self ..), ?_⟩
  intro f hf
  change ∑ j ∈ range J, f (g j) ≤ m * J / H * ∑ k ∈ range H, f k
  have map : ∀ j ∈ range J, g j ∈ range H := fun j hj =>
    mem_range.mpr (T.first (mem_range.mp hj))
  rw [← sum_fiberwise_of_maps_to map, mul_sum]
  refine sum_le_sum fun k hk => ?_
  let s := (range J).filter fun j => g j = k
  have h : ∀ j ∈ s, g j = k := fun _ hj => (mem_filter.mp hj).2
  rw [sum_congr (show s = s from rfl) (fun j hj => congrArg f (h j hj)), sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr ?_) (hf _ (mem_range.mp hk))
  exact le_trans (by exact_mod_cast cards hJ s k h) hcost

theorem exists_near {m : ℝ} (hm : 1 < m) :
    ∀ᶠ H : ℕ in atTop, ∀ᶠ J : ℕ in atTop,
      ∃ T : Chart J, T.H = H ∧ T.m = m ∧ T.Near := by
  have h : Tendsto (fun H => alpha H 1) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := log 2 * (1 : ℕ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually (ge_mem_nhds hm), eventually_gt_atTop 0] with H hm' hH
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (H / (m-1)))] with J hJ hJ'
  exact coarse m hJ hH hm' (by linarith [(div_le_iff₀ (sub_pos.mpr hm)).mp hJ'])

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Chart

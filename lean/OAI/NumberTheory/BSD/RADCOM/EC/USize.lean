module
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DivFilter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Unary sizes
Internal unary line width $w$ represents ordinary degree the largest
multiple of 8 not exceeding $w_+D^2$, hence exactly $wD^2$ eventually
for positive rational w. This convention provides even degrees for EC
jets and degrees divisible by 8 for archimedean peaks.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Filter Topology

def usize (w : ℝ) (D : ℕ) : ℕ := 8 * ⌊w * D ^ 2 / 8⌋₊

theorem usize_dvd (w : ℝ) (D : ℕ) : 8 ∣ usize w D :=
  Nat.dvd_mul_right 8 _

theorem usize_even (w : ℝ) (D : ℕ) : Even (usize w D) :=
  (show Even 8 from ⟨4, rfl⟩).mul_right _

variable {w : ℝ}

theorem usize_of_nonpos (hw : w ≤ 0) (D : ℕ) : usize w D = 0 := by
  have : w * D ^ 2 / 8 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hw (sq_nonneg _)) (by norm_num)
  rw [usize, Nat.floor_of_nonpos this, mul_zero]

theorem usize_le (hw : 0 ≤ w) (D : ℕ) : (usize w D : ℝ) ≤ w * D ^ 2 := by
  simp only [usize, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.floor_le (show 0 ≤ w * D ^ 2 / 8 by positivity)]

theorem usize_lower (w : ℝ) (D : ℕ) : w * D ^ 2 - 8 < (usize w D : ℝ) := by
  simp only [usize, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.lt_floor_add_one (w * D ^ 2 / 8)]

private theorem tendsto_sq : Tendsto (fun D : ℕ => (D : ℝ) ^ 2) divFilter atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).mono_left
    divFilter.le_atTop

theorem tendsto_usize (w : ℝ) :
    Tendsto (fun D => (usize w D : ℝ) / D ^ 2) divFilter (𝓝 (max w 0)) := by
  rcases le_total w 0 with h|h
  · simp only [max_eq_right h, usize_of_nonpos h, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  rw [max_eq_left h]
  have hlow : Tendsto (fun D : ℕ => w - 8 / D ^ 2) divFilter (𝓝 w) := by
    simpa only [sub_zero] using (tendsto_sq.const_div_atTop 8).const_sub w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [divFilter.eventually_pos] with D hD
    have hsq : 0 < (D : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hsq, sub_mul, div_mul_cancel₀ _ hsq.ne']
    exact (usize_lower w D).le
  · filter_upwards [divFilter.eventually_pos] with D hD
    exact (div_le_iff₀ (by positivity : 0 < (D : ℝ) ^ 2)).2 (usize_le h D)

theorem tendsto_usize_atTop (hw : 0 < w) :
    Tendsto (usize w) divFilter atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [(tendsto_sq.const_mul_atTop hw).eventually
    (eventually_ge_atTop (n + 8 : ℝ))] with D hD
  have : (n : ℝ) ≤ usize w D := by
    exact le_trans (le_sub_iff_add_le.mpr hD) (usize_lower w D).le
  exact_mod_cast this

/-- For nonnegative rational width, eventually exact. -/
theorem eventually_usize (hw : 0 ≤ w) (h : ∃ q : ℚ, (q : ℝ) = w) :
    ∀ᶠ D in divFilter, (usize w D : ℝ) = w * D ^ 2 := by
  obtain ⟨q, rfl⟩ := h
  have hden : (q : ℝ) * q.den = q.num.toNat := by
    have hnum : (q.num : ℝ) = q.num.toNat := by
      rw [← Int.cast_natCast q.num.toNat,
        Int.toNat_of_nonneg (Rat.num_nonneg.mpr (by exact_mod_cast hw))]
    rw [← hnum]
    have hq : (q.num : ℚ) = q * q.den :=
      (div_eq_iff (by exact_mod_cast q.den_pos.ne')).mp (Rat.num_div_den q)
    exact_mod_cast hq.symm
  filter_upwards [divFilter.eventually_dvd (Nat.mul_pos (by decide : 0 < 8) q.den_pos)]
    with D hD
  obtain ⟨k, hk⟩ := hD
  have eq : (q : ℝ) * D ^ 2 / 8 = ((q.num.toNat * k * D : ℕ) : ℝ) := by
    rw [hk]
    push_cast
    rw [← hden]
    ring
  rw [usize, eq, Nat.floor_natCast, Nat.cast_mul, Nat.cast_ofNat, ← eq]
  ring

end OAI.NumberTheory.BSD.RADCOM

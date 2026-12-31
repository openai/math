module

import Mathlib.Topology.Algebra.Order.Floor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.BalanceTheory

/-!
# Periodization and finite rotational averaging

To make continuous representatives exactly invariant under the compact
symmetry lattices, use linear interpolation over one period (between
two candidate values, not between endpoints), then a finite-group
Reynolds operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open scoped Matrix Matrix.Norms.Elementwise
local notation "Raw" => V 4 → Mat 4 4
local notation "Symb" => KV 4 → KMat 4 4

def Repeats (f : ℝ) (g : Raw) : Prop :=
  ∀ t : ℝ, (∃ n : ℤ, f * t / (2 * Real.pi) = n) → ∀ x, g (Ax.shiftT t x) = g x

def Axes (m : ℝ) (g : Raw) : Prop :=
  ∀ z : ℝ, (∃ n : ℤ, m * z / (2 * Real.pi) = n) → ∀ x, g (Ax.rot z x) = Ax.rotM z * g x * (Ax.rotM z)ᵀ

def blend (f : ℝ) (g : Raw) (x : V 4) (r : ℝ) : Mat 4 4 :=
  (1 - r) • g (Ax.shiftT (r * (2 * Real.pi / f) - x 0) x) +
    r • g (Ax.shiftT ((r - 1) * (2 * Real.pi / f) - x 0) x)

def wrap (f : ℝ) (g : Raw) : Raw :=
  fun x => blend f g x (Int.fract (f * x 0 / (2 * Real.pi)))

variable (f : ℝ) (g : Raw)

theorem repeats_wrap : Repeats f (wrap f g) := by
  rintro t ⟨n, hn⟩ x
  have e : Ax.shiftT t x 0 = x 0 + t := rfl
  have k (a : ℝ) : Ax.shiftT (a - (x 0 + t)) (Ax.shiftT t x) = Ax.shiftT (a - x 0) x := by
    rw [← Ax.shiftT_add, ← sub_sub, sub_add_cancel]
  rw [wrap, wrap, e, mul_add, add_div, hn, Int.fract_add_intCast]
  simp only [blend, e, k]

theorem continuous_wrap (h : Continuous g) : Continuous (wrap f g) := by
  apply ContinuousOn.comp_fract
  · refine Continuous.continuousOn ?_
    change Continuous (fun p : V 4 × ℝ => blend f g p.1 p.2)
    simp only [blend, Ax.shiftT_eq_add_smul]
    fun_prop
  · fun_prop
  · simp [blend]

theorem bound_wrap {b : ℝ} (h : ∀ x, ‖g x‖ ≤ b) (x) : ‖wrap f g x‖ ≤ b := by
  let r := Int.fract (f * x 0 / (2 * Real.pi))
  have h0 : 0 ≤ r := Int.fract_nonneg _
  have h1 : 0 ≤ 1 - r := sub_nonneg.mpr (Int.fract_lt_one _).le
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h _) h1) (mul_le_mul_of_nonneg_left (h _) h0)).trans
    (by rw [← add_mul, sub_add_cancel, one_mul])

theorem symm_wrap (h : ∀ x, (g x).IsSymm) (x) : (wrap f g x).IsSymm := ((h _).smul _).add ((h _).smul _)

def pull (g : Raw) (x : V 4) (t : ℝ) : Mat 4 4 :=
  (Ax.rotM t)ᵀ * g (Ax.rot t x) * Ax.rotM t

def average (m : ℝ) (g : Raw) : Raw :=
  fun x => m⁻¹ • ∑ i ∈ Finset.range ⌊m⌋₊, pull g x (i * (2 * Real.pi / m))

private theorem pull_rot (x : V 4) (z t : ℝ) :
    pull g (Ax.rot z x) t = Ax.rotM z * pull g x (t + z) * (Ax.rotM z)ᵀ := by
  have e : Ax.rotM z * (Ax.rotM z)ᵀ = 1 := by simp [← Ax.rotM_add]
  unfold pull
  rw [Ax.rotM_add, Ax.rot_add, Matrix.transpose_mul]
  simp only [mul_assoc, e, mul_one]
  rw [← mul_assoc (Ax.rotM z), e, one_mul]

private theorem pull_periodic (x : V 4) : Function.Periodic (pull g x) (2 * Real.pi) := by
  intro t
  simp only [pull, Ax.rotM, Ax.rot, Real.sin_add_two_pi, Real.cos_add_two_pi]

private theorem discrete {n : ℕ} {F : ℝ → Mat 4 4} {p : ℝ} (h : Function.Periodic F (n * p)) :
    Function.Periodic (fun t => ∑ i ∈ Finset.range n, F (i * p + t)) p := by
  intro t
  let H (i : ℕ) := F (i * p + t)
  have e : H n = H 0 := by unfold H; rw [add_comm, h, Nat.cast_zero, zero_mul, zero_add]
  calc
    _ = ∑ i ∈ Finset.range n, H (i + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold H
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc, add_comm p t]
    _ = ∑ i ∈ Finset.range n, H i := by
      apply add_right_cancel (b := H 0)
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, e]

theorem axes_average {m : ℝ} (hm : 0 < m) (hn : ∃ n : ℕ, m = n) : Axes m (average m g) := by
  rintro z ⟨k, hk⟩ x
  let p := 2 * Real.pi / m
  have hm' : (⌊m⌋₊ : ℝ) = m := by obtain ⟨_, rfl⟩ := hn; simp
  have e : Function.Periodic (pull g x) (⌊m⌋₊ *p) := by
    rw [hm', mul_comm]
    unfold p
    rw [div_mul_cancel₀ _ hm.ne']
    exact pull_periodic g x
  have ek : k * p = z := by
    unfold p
    rw [← hk]
    field_simp
  have d := (discrete e).int_mul k 0
  rw [ek, zero_add] at d
  simp only [add_zero] at d
  simp_rw [average, pull_rot]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, d, Matrix.mul_smul, Matrix.smul_mul]

theorem repeats_average (m : ℝ) (h : Repeats f g) : Repeats f (average m g) := by
  intro t ht x
  simp only [average, pull, Ax.rot_shiftT, h t ht]

theorem symm_average (m : ℝ) (h : ∀ x, (g x).IsSymm) (x) : (average m g x).IsSymm := by
  apply Matrix.IsSymm.smul
  unfold Matrix.IsSymm
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pull, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, (h _).eq, mul_assoc]

theorem continuous_average (m : ℝ) (h : Continuous g) : Continuous (average m g) := by
  have hr (z) : Continuous (Ax.rot z) := (Ax.contDiff_rot_const (k := 0) z).continuous
  unfold average pull
  fun_prop

private theorem norm_mul (A B : Mat 4 4) : ‖A * B‖ ≤ 4 * (‖A‖ * ‖B‖) := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ _k : Fin 4, ‖A‖ * ‖B‖ := (norm_sum_le ..).trans <| Finset.sum_le_sum fun k _ =>
      (norm_mul_le ..).trans (mul_le_mul A.norm_entry_le_entrywise_sup_norm
        B.norm_entry_le_entrywise_sup_norm (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp

private theorem norm_rot (t) : ‖Ax.rotM t‖ ≤ 1 := by
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Ax.rotM, Real.abs_cos_le_one, Real.abs_sin_le_one]

theorem bound_average {m b : ℝ} (hm : 0 < m) (hn : ∃ n : ℕ, m = n) (h : ∀ x, ‖g x‖ ≤ b) (x) :
    ‖average m g x‖ ≤ 16 * b := by
  have hm' : (⌊m⌋₊ : ℝ) = m := by obtain ⟨_, rfl⟩ := hn; simp
  have hb : 0 ≤ b := (norm_nonneg _).trans (h x)
  have hp (t) : ‖pull g x t‖ ≤ 16 * b := by
    rw [pull, Ax.transpose_rotM]
    calc
      _ ≤ _ := norm_mul _ _
      _ ≤ 4 * ((4 * (1 * b)) * 1) := by
        gcongr
        · refine (norm_mul ..).trans ?_
          gcongr
          · exact norm_rot _
          · exact h _
        · exact norm_rot _
      _ = 16 * b := by ring
  rw [average, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_le_iff₀ hm]
  calc
    _ ≤ ∑ _i ∈ Finset.range ⌊m⌋₊, 16 * b := (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => hp _)
    _ = _ := by simp [hm']

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit

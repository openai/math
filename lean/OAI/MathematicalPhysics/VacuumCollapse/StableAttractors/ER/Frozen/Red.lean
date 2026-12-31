module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI

-- internal

/-!
# No linear-growth trapped covector in the subcritical window (V G1)

Consequence of the dichotomy.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.Red

set_option autoImplicit false

open Wave Filter Real
open scoped Matrix.Norms.Elementwise Topology

-- begin internal

private theorem decay (C D : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => C * (1+n) * (D * exp (-(r*n)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => r*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hr
  have h := ((tendsto_exp_neg_atTop_nhds_zero.comp ht).add
    (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul r⁻¹)).const_mul (C*D)
  simp only [mul_zero, add_zero, pow_one, Function.comp_apply] at h
  apply h.congr'
  filter_upwards with n
  field_simp

/-- A column that decays in one time direction can't be detected by the
covector. -/
private theorem column {ι : Type} [Fintype ι] (x : ι → ℂ) {C D r : ℝ}
    (hr : 0 < r) (U : ℕ → Matrix ι ι ℝ) (M : Matrix ι ι ℝ)
    (h : ∀ n (y : ι → ℝ), ‖∑ i, x i * y i‖ ≤ C * (1+n) * ‖(U n).mulVec y‖)
    (hd : ∀ n, ‖U n * M‖ ≤ D * exp (-(r*n))) (k : ι) :
    ∑ i, x i * M i k = 0 := by
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto' (decay |C| D hr)
  intro n
  refine (h n (M.col k)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    (le_trans ?_ (hd n)) (norm_nonneg _) (by positivity))
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    Matrix.norm_entry_le_entrywise_sup_norm (U n * M)

-- end internal

/-- If a covector on polarizations can be transported dually with at
most linear growth at periods in both time directions, it's zero. -/
public theorem exclude {s : Frozen} {g : TenF} {P κ j : ℝ} {r : ℕ}
    (h : s.Red g P κ r) {L : LinearEq IdS} (hL : L.OpticLike (s.eWave g))
    (hj : 1/2 < j) (hj' : j ≤ r)
    {e : Bool} {z} (hz : Trapped L.prin e 0 z) {x : IdS → ℂ} {C : ℝ}
    (hx : ∀ (n : ℤ) (y : IdS → ℝ), ‖∑ i, x i * y i‖ ≤ C * (1+|(n : ℝ)|) *
      ‖(weightedTransport L e j 0 (n*P) z).mulVec y‖) :
    x = 0 := /-impl-/ by
  obtain ⟨_, A, hA⟩ := h.toOptic.split hL e
  obtain ⟨D, _, hd⟩ := h.dichotomy hL hA hj hj'
  funext k
  have hp := h.period
  have hk := h.pos
  have hslow : ∑ i, x i * A 0 z i k = 0 := by
    refine column (C := C) (D := D) x (show 0 < 0.30 * κ * P by positivity)
      (fun n => weightedTransport L e j 0 (-(n : ℝ)*P) z) _ ?_ ?_ k
    · intro n y
      simpa using hx (-n) y
    · intro n
      have ht : -(n : ℝ)*P ≤ 0 := by rw [neg_mul, neg_nonpos]; positivity
      rw [show -(0.30 * κ * P * n) = -0.30 * κ * (0 - -(n : ℝ)*P) by ring]
      exact (hd _ _ _ hz).2 ht
  have hfast : ∑ i, x i * (1 - A 0 z) i k = 0 := by
    refine column (C := C) (D := D) x (show 0 < 15 * P by positivity)
      (fun n => weightedTransport L e j 0 (n*P) z) _ ?_ ?_ k
    · intro n y
      simpa using hx n y
    · intro n
      rw [show -(15 * P * n) = -15 * ((n : ℝ)*P - 0) by ring]
      exact (hd _ _ _ hz).1 (by positivity)
  simpa [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply,
    apply_ite, hslow]
    using hfast

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.Red

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge.Smooth

/-! # Sharp transfer by slow variation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge

open MeasureTheory Set Filter
open scoped Topology

def Slow (u : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ᶠ x in atTop,
    ∀ y, |y-x| ≤ h → x * ‖u y - u x‖ ≤ C*h

variable {u : ℝ → ℂ}

theorem Slow.path (hu : Slow u) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ᶠ x in atTop,
      ∀ y, x/2 ≤ y → x * ‖u y - u x‖ ≤ D * (h + |y-x|) := by
  obtain ⟨C,hC,H⟩ := hu
  refine ⟨2*C, by positivity, fun h hh => ?_⟩
  obtain ⟨a,ha⟩ := eventually_atTop.mp (H h hh)
  have hp := hh.1
  filter_upwards [eventually_ge_atTop (2*a), eventually_ge_atTop 0] with x hx hx0
  intro y hy
  obtain ⟨n,hn⟩ : ∃ n : ℕ, |y-x| < n*h := by
    simpa [div_lt_iff₀ hp] using exists_nat_gt (|y-x|/h)
  induction n generalizing y with
  | zero => simp only [Nat.cast_zero, zero_mul] at hn; exact absurd hn (abs_nonneg _).not_gt
  | succ n ih =>
    rcases le_or_gt |y-x| h with e|e
    · apply (ha x (by linarith) y e).trans
      gcongr
      · linarith
      · simp
    obtain ⟨z,hz,dz,step⟩ : ∃ z, x/2 ≤ z ∧ |y-x| = |z-x| + h ∧ |y-z| ≤ h := by
      rcases lt_abs.mp e with e'|e'
      · exact ⟨y-h, by grind⟩
      · exact ⟨y+h, by grind⟩
    rw [Nat.cast_succ] at hn
    calc
      _ ≤ x * ‖u y - u z‖ + x * ‖u z - u x‖ := by
        rw [← mul_add]
        gcongr
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (C*h) + 2*C * (h + |z-x|) := by
        apply add_le_add _ (ih z hz (by linarith))
        calc
          _ ≤ 2*z * ‖u y - u z‖ := by gcongr; linarith
          _ ≤ _ := by rw [mul_assoc]; gcongr 1; exact ha z (by linarith) y step
      _ = _ := by rw [dz]; ring

private theorem global_bound (hu : Boundary u) (hs : Slow u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ᶠ x in atTop,
      ∀ y, x * ‖u y - u x‖ ≤ C * (h + |y-x|) := by
  obtain ⟨B,hB,b⟩ := hu.bounded
  obtain ⟨D,hD,d⟩ := hs.path
  refine ⟨max D (4*B), by positivity, fun h hh => ?_⟩
  have hp := hh.1
  filter_upwards [d h hh, eventually_ge_atTop 0] with x hx hx0
  intro y
  rcases le_or_gt (x/2) y with e|e
  · exact (hx y e).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  calc
    _ ≤ (2*(h+|y-x|)) * (B+B) := by
      gcongr
      · linarith [neg_le_abs (y-x)]
      · exact (norm_sub_le ..).trans (add_le_add (b _) (b _))
    _ = 4*B*(h+|y-x|) := by ring
    _ ≤ _ := by gcongr; exact le_max_right ..

theorem Boundary.sharp (hu : Boundary u) (hs : Slow u) :
    Tendsto (fun x : ℝ => (x:ℂ) * u x) atTop (𝓝 0) := by
  obtain ⟨φ,total,H⟩ := hu.smooth
  obtain ⟨C,hC,W⟩ := global_bound hu hs
  let p t := ‖φ t‖ + |t| * ‖φ t‖
  have pi : Integrable p := φ.integrable.norm.add
    (by simpa using φ.integrable_pow_mul volume 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have l : Tendsto (fun h => C*h * ∫ t, p t) (𝓝[>] 0) (𝓝 0) := by
    have a : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (a.const_mul C).mul_const (∫ t, p t)
  obtain ⟨h,lh,hh⟩ := ((l.eventually (gt_mem_nhds (half_pos hε))).and
    (Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  have hp := hh.1
  filter_upwards [(H h hp).eventually (gt_mem_nhds (half_pos hε)), W h hh,
    eventually_ge_atTop 0] with x hav wb hx
  have wx : ‖(x:ℂ) * (average u φ h x - u x)‖ ≤ C*h * ∫ t, p t := by
    have e : average u φ h x - u x = ∫ t, φ t * (u (x + h*t) - u x) := by
      obtain ⟨B,hB,b⟩ := hu.bounded
      simp_rw [mul_sub]
      rw [integral_sub, integral_mul_const, total, one_mul]
      · rfl
      · exact φ.integrable.mul_bdd
          (hu.ae h x) (.of_forall fun _ => b _)
      · exact φ.integrable.mul_const _
    rw [e, ← integral_const_mul, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (pi.const_mul _)
    refine .of_forall fun t => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, norm_mul, mul_left_comm x]
    apply (mul_le_mul_of_nonneg_left (wb (x + h*t)) (norm_nonneg _)).trans
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hp]
    unfold p
    exact le_of_eq (by ring)
  rw [dist_zero_right]
  calc
    _ ≤ ‖(x:ℂ) * (average u φ h x - u x)‖ + ‖(x:ℂ) * average u φ h x‖ := by
      rw [mul_sub, norm_sub_rev]
      exact norm_le_norm_sub_add _ _
    _ < ε/2 + ε/2 := by
      apply add_lt_add (wx.trans_lt lh)
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx]
    _ = ε := add_halves _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge

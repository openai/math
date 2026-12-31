module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Base

/-!
# Spin direction estimates

On the spinning backdrops, all parameters compared to the target within
the error budget will have positive spin radius, dominate that budget by
an arbitrarily large factor and nearly agree in **direction**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

set_option autoImplicit false

open SmoothBranching

open Filter Kerr Kerr.Model

private lemma direction {n : ℕ} (a b : V n) (hb : b ≠ 0) :
    rad a * rad (dir b - dir a) ≤ 2 * rad (b - a) := by
  rw [← abs_of_nonneg (rad_nonneg a), ← rad_smul, smul_sub, rad_smul_dir]
  have e : rad a • dir b - a = (rad a - rad b) • dir b + (b - a) := by
    rw [sub_smul, rad_smul_dir, sub_add_sub_cancel]
  rw [e, two_mul]
  refine (rad_add_le ..).trans (add_le_add ?_ le_rfl)
  rw [rad_smul, rad_dir hb, mul_one, rad_sub_comm]
  exact abs_rad_sub_rad_le ..

private lemma spin_diff (p q : V 4) : rad (spin q - spin p) ≤ 2 * ‖q - p‖ :=
  (rad_le (sp (q - p))).trans
    (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) (norm_sp_le _) (norm_nonneg _) zero_le_two)

variable {d : Backdrop} {n : ℕ} {δ η : ℝ} {q : V 4}

public lemma Spinning.pos_p (h : d.Spinning n δ) : 0 < rad (Model.spin d.p) :=
  pos_of_mul_pos_right (h.pos.trans_le h.spin) (h.pos.trans_le h.le).le

private lemma at_spin (h : d.Spinning n δ) (hδ : 4 * δ ≤ η) (hsmall : δ ≤ 1 / 4)
    (hq : ‖q - d.p‖ ≤ d.ε) :
    0 < rad (spin q) ∧ d.ε ≤ η * rad (spin q) ∧
      rad (dir (spin q) - dir (spin d.p)) ≤ η := by
  have hδ0 := (h.pos.trans_le h.le).le
  have hp := h.pos_p
  have hdiff := (spin_diff d.p q).trans
    (mul_le_mul_of_nonneg_left (hq.trans h.spin) zero_le_two)
  have hqp : rad (spin d.p) ≤ 2 * rad (spin q) := by
    have hl := rad_sub_rad_le (spin d.p) (spin q)
    rw [rad_sub_comm] at hl
    linarith only [hl, hdiff, mul_le_mul_of_nonneg_right hsmall hp.le]
  have hq0 := pos_of_mul_pos_right (hp.trans_le hqp) zero_le_two
  refine ⟨hq0, h.spin.trans ?_, (mul_le_mul_iff_right₀ hp).mp ?_⟩
  · calc
      _ ≤ δ * (2 * rad (spin q)) := mul_le_mul_of_nonneg_left hqp hδ0
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hδ, hδ0]) hq0.le
  · exact (direction _ _ (rad_pos_iff.mp hq0)).trans
      (by linarith only [hdiff, mul_le_mul_of_nonneg_right hδ hp.le])

public lemma spin_est (hη : 0 < η) :
    ∀ᶠ d in spinning, ∀ q, ‖q - d.p‖ ≤ d.ε →
      0 < rad (spin q) ∧ d.ε ≤ η * rad (spin q) ∧
      rad (dir (spin q) - dir (spin d.p)) ≤ η := by
  let δ := min (η / 4) (1 / 4)
  have hδ : 4 * δ ≤ η := by linarith only [show δ ≤ η / 4 from min_le_left ..]
  exact (eventually_spin 0 (show 0 < δ by unfold δ; positivity)).mono fun _ hd _ =>
    at_spin hd hδ (min_le_right ..)

public lemma spin_final (hη : 0 < η) :
    ∀ᶠ d in spinning, 0 < rad (spin d.m.final) ∧ d.ε ≤ η * rad (spin d.m.final) ∧
      rad (dir (spin d.m.final) - dir (spin d.p)) ≤ η := by
  filter_upwards [spin_est hη, eventually_settles.filter_mono spinning_le] with d he hs
  exact he _ hs.final_near

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNSeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRoundProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Bearings in round skies

Comparison between directions of pulse-frame, spatial velocity and momentum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Matrix Bichar
sb_fix_matrix

variable {δ : ℝ}

namespace IsRound
variable {G : Mat 4 4} {T : V 4} (h : IsRound G T δ)
include h

public lemma mono {ε : ℝ} (hle : δ ≤ ε) : IsRound G T ε := by
  obtain ⟨E, h⟩ := h
  exact ⟨E, { h with
    spatial := fun n hn => (h.spatial n hn).trans_le hle
    dual := fun n hn => (h.dual n hn).trans_le hle }⟩

public lemma smul {r : ℝ} (hr : 0 < r) : IsRound G (r • T) δ := by
  obtain ⟨E, h⟩ := h
  refine ⟨E, { h with target := h.sliced.good.time_smul hr h.target, axis := ?_ }⟩
  obtain ⟨u, hu, he⟩ := h.axis
  exact ⟨u/r, div_pos hu hr, by rw [smul_smul, div_mul_cancel₀ _ hr.ne', he]⟩

public lemma vel {p : V 3} (hp : p ≠ 0) : rad (dir (Bichar.vel G p) + dir p) < 2*δ := by
  rw [← dir_mom_tang h.sliced hp, mom, sp_neg, dir_neg, ← sub_eq_add_neg,
    ← sp_tang]
  exact h.spatial_dual (tang_null h.sliced hp) zero_lt_one

end IsRound

namespace Rig.Seat

variable {g : Met} {v : Vertex} (h : Seat g v) {F : Mat 4 4} {n m : V 3}
include h

section
variable (hr : RoundFrame (g v.x) (v.E.col 0) δ F)
include hr

lemma common_axis : F.col 0 = v.E.col 0 := by
  obtain ⟨u, hu, he⟩ := hr.axis
  have h1 := congrArg (fun M : Mat 4 4 => M 0 0) hr.ortho
  change SmoothBranching.pull (g v.x) F 0 0 = eta 4 0 0 at h1
  rw [pull_apply, he, bil_smul_smul, ← pull_apply, h.pull, eta_zero, mul_neg,
    mul_one, neg_inj] at h1
  have : u = 1 := (sq_eq_sq₀ hu.le zero_le_one).mp (by rwa [one_pow])
  rwa [this, one_smul] at he

lemma common_rad {u : ℝ} (he : v.E *ᵥ tx u n = F *ᵥ tx u m) :
    rad n = rad m := by
  have hz := congrArg (fun y => bil (g v.x) y y) he
  rw [← bil_pull, ← bil_pull, h.pull, hr.ortho, bil_eta_tx, bil_eta_tx] at hz
  exact congrArg Real.sqrt (add_left_cancel hz)

lemma partner (hn : rad n = 1) :
    ∃ m, v.E *ᵥ tx 1 n = F *ᵥ tx 1 m ∧
      rad (-(dir (sp (v.k n))) - m) < δ := by
  obtain ⟨y, hy⟩ := mulVec_surjective_iff_det_ne.mpr hr.det_pos.ne' (v.E *ᵥ tx 1 n)
  rw [← tx_sp y] at hy
  have hz := congrArg (bil (g v.x) (F.col 0)) hy
  have hc (E : Mat 4 4) : E.col 0 = E *ᵥ tx 1 0 := by rw [tx_single_zero, mulVec_single_one]
  rw [hc F, ← bil_pull, ← hc F, common_axis h hr, hc v.E, ← bil_pull,
    hr.ortho, h.pull, bil_eta_tx, bil_eta_tx, zero_dotProduct, zero_dotProduct,
    add_zero, add_zero, one_mul, one_mul, neg_inj] at hz
  rw [hz] at hy
  refine ⟨_, hy.symm, ?_⟩
  have hk : -(v.k n) = g v.x *ᵥ (F *ᵥ tx 1 (sp y)) := by
    rw [hy, ← neg_inj, neg_neg, ← mulVec_neg, ← h.raise_k,
      mulVec_inv_mulVec₀ h.sliced.det_ne]
  rw [← dir_neg, ← sp_neg, hk]
  exact hr.dual _ ((common_rad h hr hy.symm).symm.trans hn)

end

public theorem sky_add (hr : IsRound (g v.x) (v.E.col 0) δ)
    (hn : rad n = 1) (hm : rad m = 1) :
    |rad (dir (sp (v.k n)) + dir (sp (v.k m))) - rad (n + m)| < 2*δ := by
  obtain ⟨F, hr⟩ := hr
  obtain ⟨x, hx, hx'⟩ := partner h hr hn
  obtain ⟨y, hy, hy'⟩ := partner h hr hm
  have hr' : rad (n + m) = rad (x + y) := by
    apply common_rad h hr (u := 1 + 1)
    rw [tx_add, tx_add, mulVec_add, mulVec_add, hx, hy]
  rw [hr', ← rad_neg, two_mul]
  apply (abs_rad_sub_rad_le ..).trans_lt
  rw [show ∀ a b : V 3, -(a + b) - (x + y) = (-a - x) + (-b - y)
    by intros; abel]
  exact (rad_add_le ..).trans_lt (add_lt_add hx' hy')

public theorem sky_sub (hr : IsRound (g v.x) (v.E.col 0) δ)
    (hn : rad n = 1) (hm : rad m = 1) :
    |rad (dir (sp (v.k n)) - dir (sp (v.k m))) - rad (n - m)| < 2*δ := by
  obtain ⟨F, hr⟩ := hr
  obtain ⟨x, hx, hx'⟩ := partner h hr hn
  obtain ⟨y, hy, hy'⟩ := partner h hr hm
  have hr' : rad (n - m) = rad (x - y) := by
    apply common_rad h hr (u := 1 - 1)
    rw [tx_sub, tx_sub, mulVec_sub, mulVec_sub, hx, hy]
  rw [hr', ← rad_neg, two_mul]
  apply (abs_rad_sub_rad_le ..).trans_lt
  rw [show ∀ a b : V 3, -(a - b) - (x - y) = (-a - x) - (-b - y)
    by intros; abel]
  exact (rad_sub_le ..).trans_lt (add_lt_add hx' hy')

public lemma dir_sp_k_view {p : V 3} (hp : p ≠ 0) :
    dir (sp (v.k (v.view (g v.x) p))) = dir p := by
  rw [← dir_smul (h.freq_pos hp), h.sp_k_view hp]

public lemma aperture (hr : IsRound (g v.x) (v.E.col 0) 0.0001) {p : V 3} (hp : rad p = 1)
    (gap : rad (dir (sp (v.k axis)) + p) ≤ 0.1) :
    v.view (g v.x) p 0 < -0.8 := by
  have hp' : p ≠ 0 := rad_pos_iff.mp (by rw [hp]; exact zero_lt_one)
  have ha := (abs_lt.mp (h.sky_add hr rad_axis (h.rad_view hp'))).1
  rw [h.dir_sp_k_view hp', dir_eq hp] at ha
  have hg := (le_abs_self _).trans ((norm_le_pi_norm (axis + v.view (g v.x) p) 0).trans
    (norm_le_rad _))
  rw [Pi.add_apply, show axis 0 = 1 from rfl] at hg
  linarith only [ha, hg, gap]

end Rig.Seat

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

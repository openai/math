module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# The spatial-end chamber

Conventions for incoming-radiation proof. In corner coordinates
`y=(T,X)`, past null infinity is at `T=-R`, `R=` Euclidean radius.
We foliate near that corner by levels of `0.4R - T`. Our analysis
here runs up to an outflow surface `T=aR` (`0<a<0.1`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

def gap (y : V 4) : ℝ := 0.4 * rad (sp y) - y 0

def late (y : V 4) : ℝ := topTime - gap y

def zone (a : ℝ) : Set (V 4) :=
  {y | 0 < rad (sp y) ∧ -rad (sp y) ≤ y 0 ∧ y 0 ≤ a * rad (sp y)}

def sector (a cap : ℝ) : Set (V 4) :=
  zone a ∩ {y | gap y ≤ cap}

variable {a b : ℝ} {y : V 4}

theorem continuous_gap : Continuous gap :=
  (continuous_const.mul (continuous_rad.comp continuous_sp)).sub (continuous_apply 0)

theorem continuous_late : Continuous late := continuous_const.sub continuous_gap

theorem contDiffAt_gap {k : ℕ∞ω} (hy : sp y ≠ 0) : ContDiffAt ℝ k gap y :=
  (contDiffAt_const.mul ((contDiffAt_rad hy).comp y contDiff_sp.contDiffAt)).sub
    (by fun_prop)

theorem gap_smul {d : ℝ} (hd : 0 ≤ d) (y : V 4) : gap (d • y) = d * gap y := by
  rw [gap, gap, sp_smul, rad_smul, abs_of_nonneg hd, Pi.smul_apply, smul_eq_mul]
  ring

theorem smul_mem_zone {d : ℝ} (hd : 0 < d) (hy : y ∈ zone a) : d • y ∈ zone a := by
  rw [zone, mem_ofPred, sp_smul, rad_smul, abs_of_pos hd, Pi.smul_apply, smul_eq_mul,
    mul_left_comm a d, ← mul_neg]
  exact ⟨mul_pos hd hy.1, mul_le_mul_of_nonneg_left hy.2.1 hd.le,
    mul_le_mul_of_nonneg_left hy.2.2 hd.le⟩

theorem zone_mono (h : a ≤ b) : zone a ⊆ zone b :=
  fun _ hy => ⟨hy.1, hy.2.1, hy.2.2.trans (mul_le_mul_of_nonneg_right h hy.1.le)⟩

theorem sector_mono {c d : ℝ} (h : a ≤ b) (h' : c ≤ d) : sector a c ⊆ sector b d :=
  fun _ hy => ⟨zone_mono h hy.1, le_trans hy.2 h'⟩

theorem gap_pos (ha : a < 0.4) (hy : y ∈ zone a) : 0 < gap y :=
  sub_pos.mpr (lt_of_le_of_lt hy.2.2 (mul_lt_mul_of_pos_right ha hy.1))

theorem gap_lower (hy : y ∈ zone a) : (0.4 - a) * rad (sp y) ≤ gap y := by
  rw [gap, sub_mul]
  exact sub_le_sub_left hy.2.2 _

theorem gap_upper (hy : y ∈ zone a) : gap y ≤ 1.4 * rad (sp y) := by
  unfold gap
  linarith only [hy.2.1]

theorem norm_le_of_mem_zone (ha : a ≤ 1) (hy : y ∈ zone a) : ‖y‖ ≤ rad (sp y) := by
  conv_lhs => rw [← tx_sp y, norm_tx, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨hy.2.1, hy.2.2.trans (mul_le_of_le_one_left hy.1.le ha)⟩)
    (norm_le_rad _)

theorem mem_zone_of_gap_pos (hg : 0 < gap y)
    (hm : -rad (sp y) ≤ y 0) (hp : y 0 ≤ a * rad (sp y)) : y ∈ zone a := by
  exact ⟨by unfold gap at hg; linarith only [hg, hm], hm, hp⟩

theorem isCompact_zone_inter (ha : a < 0.4) {d : ℝ} (hd : 0 < d) (c : ℝ) :
    IsCompact (zone a ∩ gap ⁻¹' Icc d c) := by
  apply (isCompact_closedBall (0 : V 4) (c / (0.4 - a))).of_isClosed_subset
  · have r := continuous_rad.comp (continuous_sp (n := 3))
    have t := continuous_apply (A := fun _ : Fin 4 => ℝ) 0
    have h₁ := (isClosed_le r.neg t).inter (isClosed_le t (r.const_mul a))
    have h₂ : IsClosed (gap ⁻¹' Icc d c) := isClosed_Icc.preimage continuous_gap
    refine (congrArg IsClosed ?_).mp (h₁.inter h₂)
    ext y
    exact ⟨fun h => ⟨mem_zone_of_gap_pos (hd.trans_le h.2.1) h.1.1 h.1.2, h.2⟩,
      fun h => ⟨h.1.2, h.2⟩⟩
  · intro y hy
    apply mem_closedBall_zero_iff.mpr
    apply (norm_le_of_mem_zone (ha.le.trans (by norm_num)) hy.1).trans
    exact (le_div_iff₀' (sub_pos.mpr ha)).mpr ((gap_lower hy.1).trans hy.2.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

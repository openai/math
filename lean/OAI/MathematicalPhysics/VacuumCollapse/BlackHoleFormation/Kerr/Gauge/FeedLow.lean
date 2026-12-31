module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Feed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlLow

/-!
# Low order properties of the feedback expression
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open SmoothBranching.CEFE Thread
open _root_.Filter _root_.Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology _root_.ContDiff

lemma cd_cutoff_spatial : ContDiff ℝ ∞ (fun y : V 3 => cutoff (2 - rad y)) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y = 0
  · subst y
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h : rad (0 : V 3) < 1 := by rw [rad_zero]; norm_num
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds h)).mono fun _ h' =>
      cutoff_zero (le_trans (by linarith only [h']) (le_abs_self _))
  exact cutoff_cd.contDiffAt.comp y (contDiffAt_const.sub (contDiffAt_rad hy))

lemma cd_snapshot {a : V 4 → Frm TAlg} {t : ℝ} {y : V 3} {n : ℕ∞ω}
    (ha : ContDiffAt ℝ n a (tx t y)) :
    ContDiffAt ℝ n (snapshot a t) y := by
  have hp := contDiffAt_pi.mp (ha.comp y (contDiffAt_const.tx contDiffAt_id))
  exact contDiffAt_pi.mpr fun i => hp i.succ

variable [Ctrl] [CtrlLow]

lemma cd_target {α : Snapshot} (ha : ∀ y ∈ belt 0.01, ContDiffAt ℝ ∞ α y) :
    ContDiff ℝ ∞ (target α) :=
  cd_cutoff_spatial.smul (CtrlLow.smooth_prim ha)

lemma launched_zero (z : V 4) (α : Snapshot) :
    launched 0 z α = target α (sp z) := by
  rw [launched, neg_zero, flow_zero, CtrlLow.carry_zero]

lemma cd_launched (T : ℝ) {z : V 4} (hx : x z < 2)
    {α : Snapshot} (ha : ∀ y ∈ belt 0.01, ContDiffAt ℝ ∞ α y) :
    ContDiffAt ℝ ∞ (fun w => launched (w 0 - T) w α) z := by
  have ht : ContDiffAt ℝ ∞ (fun w => w 0 - T) z :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.sub contDiffAt_const
  have hc : ContDiffAt ℝ ∞ (fun w => Ctrl.carry (w 0 - T) (sp w)) z :=
    (CtrlLow.smooth_carry _ (x_lt_iff.mp hx)).comp
      (f := fun w : V 4 => (w 0 - T, sp w)) z
      (ht.prodMk contDiff_sp.contDiffAt)
  exact hc.clm_apply ((cd_target ha).contDiffAt.comp z
    (contDiff_sp.contDiffAt.comp z (contDiffAt_flow ht.neg contDiffAt_id hx)))

lemma cd_feed (T : ℝ) {z : V 4} (hx : x z < 2)
    {α : Snapshot} (ha : ∀ y ∈ belt 0.01, ContDiffAt ℝ ∞ α y) :
    ContDiffAt ℝ ∞ (fun w => feed (w 0 - T) w α) z := by
  simp only [feed_apply]
  have ht : ContDiffAt ℝ ∞ (fun w => w 0 - T) z :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.sub contDiffAt_const
  exact (bump_cd.contDiffAt.comp z ht).neg.smul (cd_launched T hx ha)

lemma feed_congr (s : ℝ) (z : V 4) {α β : Snapshot}
    (h : EqOn α β (belt 0.01)) : feed s z α = feed s z β := by
  simp only [feed_apply, launched, target, (CtrlLow.congr h).2]

lemma feed_bound (s : ℝ) (z : V 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Snapshot) (b : ℝ),
      (∀ y ∈ belt 0.01, ContDiffAt ℝ 2 a y) →
      (∀ y ∈ belt 0.01, jnorm 2 a y ≤ b) →
      ‖feed s z a‖ ≤ C * b := by
  obtain ⟨C, hC, h⟩ := CtrlLow.bound
  let P := Ctrl.carry s (sp z)
  let y := sp (flow (-s) z)
  refine ⟨(‖-bump s‖+1) * ((‖P‖+1)*C), by positivity, ?_⟩
  intro a b ha hb
  have ht : ‖target a y‖ ≤ C * b := by
    obtain ⟨hl, hu⟩ := cutoff_bounds (2 - rad y)
    rw [target, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ((h a b ha hb).2 y)
  rw [feed_apply, launched, norm_smul, mul_assoc, mul_assoc (‖P‖+1)]
  calc
    _ ≤ ‖-bump s‖ * (‖P‖ * ‖target a y‖) :=
      mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)
    _ ≤ _ := by gcongr <;> simp

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

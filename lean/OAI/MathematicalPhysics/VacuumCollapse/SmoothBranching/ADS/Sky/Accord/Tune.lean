module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Accord.Accord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Tuning all ten charges

Proof of `Accord.API` (cf. ADb4.1). Let `x` be the compact part
of the reference charge vector. We linearize the boost action there.
Its compact response vanishes. Its boost response has a bounded inverse
(using the energy-spin gap). Hence we calibrate the boost knob to get
the expected boost charge response, at scale `width / r^3`.

Applied to actual charges of any launch in the degree argument, the errors
in this computation are small even compared to the finer compact control
scale. We get an extra block of the degree map by measuring charge
difference (after boosts), linearly normalized. This block is close to
projection and detects the full difference.

For `warp` we give uniform estimates also on the inverse displacement,
even extended slightly off the cylinder. We can thus invoke covariance
of charges also for this final composition in the marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Accord

set_option autoImplicit false
noncomputable section

section

open Charge
open scoped ContDiff Real Matrix

/-! ## Linear response to boost -/

private lemma cross_bound (u v : V 3) : rad (crossProduct u v) ≤ rad u * rad v := by
  apply le_of_sq_le_sq _ (mul_nonneg (rad_nonneg _) (rad_nonneg _))
  rw [mul_pow, rad_sq, rad_sq, rad_sq, cross_dot_cross, dotProduct_comm v u]
  exact sub_le_self _ (mul_self_nonneg _)

private lemma block {j u v : V 3} {a b e c : ℝ} (ha : |a| = 1) (hb : |b| = 1)
    (hu : rad v ≤ rad u) (hc : c ≤ |e| - rad j) :
    c * rad u ≤ 2 * ‖(a*e) • u + b • crossProduct j v‖ := by
  calc
    _ ≤ (|e| - rad j) * rad u := mul_le_mul_of_nonneg_right hc (rad_nonneg _)
    _ = rad ((a*e) • u) - rad j * rad u := by rw [sub_mul, rad_smul, abs_mul, ha, one_mul]
    _ ≤ rad ((a*e) • u) - rad (-(b • crossProduct j v)) := by
      rw [rad_neg, rad_smul b, hb, one_mul]
      exact sub_le_sub_left ((cross_bound _ _).trans
        (mul_le_mul_of_nonneg_left hu (rad_nonneg _))) _
    _ ≤ rad ((a*e) • u + b • crossProduct j v) := by
      simpa only [sub_neg_eq_add] using rad_sub_rad_le ((a*e) • u) (-(b • crossProduct j v))
    _ ≤ _ := (rad_le _).trans
      (mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg _))

variable {g : Motion} {R : ℝ}

private lemma gap_bound (hg : g.Valid R) (x : ChargeVec) (w : Knob)
    {c : ℝ} (hc : 0 < c) (hx : c ≤ |x.1| - rad x.2.1) :
    c * ‖w‖ ≤ 2 * ‖(g.lin w x).tail‖ := by
  obtain ⟨a, b, ha, hb, E⟩ := hg.response w x
  rw [E, Prod.norm_def w, Prod.norm_def]
  rcases le_total (rad w.1) (rad w.2) with h | h
  · exact (mul_le_mul_of_nonneg_left (max_le ((norm_le_rad _).trans h) (norm_le_rad _))
        hc.le).trans <| (block ha hb h hx).trans <|
      mul_le_mul_of_nonneg_left (le_max_left ..) zero_le_two
  · have ha' : |-a| = 1 := (abs_neg _).trans ha
    exact (mul_le_mul_of_nonneg_left (max_le (norm_le_rad _) ((norm_le_rad _).trans h))
        hc.le).trans <| (block ha' hb h hx).trans <|
      mul_le_mul_of_nonneg_left (le_max_right ..) zero_le_two

private lemma calibrator (hg : g.Valid R) (x : ChargeVec)
    {c : ℝ} (hc : 0 < c) (hx : c ≤ |x.1| - rad x.2.1) :
    ∃ H : Knob ≃L[ℝ] Knob,
      (∀ w, (g.lin w x).tail = H w) ∧
      (∀ w, c * ‖w‖ ≤ 2 * ‖H w‖) := by
  let F : Knob →ₗ[ℝ] Knob :=
    { toFun := fun w => (g.lin w x).tail
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  have h (w) : c * ‖w‖ ≤ 2 * ‖F w‖ := gap_bound hg x w hc hx
  have hi : Function.Injective F := by
    intro w v e
    have hz := h (w - v)
    rw [map_sub, e, sub_self, norm_zero, mul_zero] at hz
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hz hc))
  exact ⟨(LinearEquiv.ofInjectiveEndo F hi).toContinuousLinearEquiv, fun _ => rfl, h⟩

/-! ## Taylor bound -/

private lemma quadratic {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiffAt ℝ 2 f 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ w, ‖w‖ ≤ r → ContinuousAt f w ∧
        ‖f w - f 0 - fderiv ℝ f 0 w‖ ≤ C * ‖w‖ * ‖w‖ := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  obtain ⟨c, hc⟩ := hD.isBigO_sub.bound
  obtain ⟨r, hr, hl⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((hf.eventually (by simp)).and hc)
  have hp := lt_of_lt_of_le zero_lt_one (le_max_left 1 c)
  refine ⟨r, max 1 c, hr, hp, ?_⟩
  intro w hw
  refine ⟨(hl (mem_closedBall_zero_iff.mpr hw)).1.continuousAt, ?_⟩
  suffices ‖f w - f 0 - fderiv ℝ f 0 (w - 0)‖ ≤ max 1 c * ‖w‖ * ‖w - 0‖ by simpa
  refine (convex_closedBall 0 ‖w‖).norm_image_sub_le_of_norm_fderiv_le' ?_ ?_
    (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
  · intro x hx
    exact (hl (Metric.closedBall_subset_closedBall hw hx)).1.differentiableAt (by decide)
  · intro x hx
    exact (hl (Metric.closedBall_subset_closedBall hw hx)).2.trans
      (mul_le_mul (le_max_right ..) (by rwa [← dist_eq_norm]) (norm_nonneg _) hp.le)

/-- Evaluate the linear response on nearby `x` rather than the actual charge vector `y`. -/
private def Remainder (g : Motion) (r C : ℝ) : Prop :=
  ∀ w, ‖w‖ ≤ r → ContinuousAt g.act w ∧
    ∀ x y, ‖g.act w y - y - g.lin w x‖ ≤ C * ‖w‖ * (‖w‖ * ‖y‖ + ‖y - x‖)

private lemma remainder (hg : g.Valid R) : ∃ r C, 0 < r ∧ 0 < C ∧ Remainder g r C := by
  obtain ⟨r, B, hr, hB, hb⟩ := quadratic hg.act_cd
  let C := max B ‖g.lin‖
  refine ⟨r, C, hr, hB.trans_le (le_max_left ..), ?_⟩
  intro w hw
  refine ⟨(hb w hw).1, ?_⟩
  intro x y
  calc
    _ = ‖(g.act w - g.act 0 - g.lin w) y + g.lin w (y - x)‖ := by
      rw [map_sub]
      simp only [sub_apply, hg.act_zero]
      rw [← add_sub_assoc, sub_add_cancel]
    _ ≤ ‖g.act w - g.act 0 - g.lin w‖ * ‖y‖ + ‖g.lin w‖ * ‖y - x‖ :=
      (norm_add_le ..).trans (add_le_add (ContinuousLinearMap.le_opNorm ..)
        (ContinuousLinearMap.le_opNorm ..))
    _ ≤ C * ‖w‖ * ‖w‖ * ‖y‖ + C * ‖w‖ * ‖y - x‖ := by
      have h₁ : ‖g.act w - g.act 0 - g.lin w‖ ≤ B * ‖w‖ * ‖w‖ := (hb w hw).2
      have h₂ := g.lin.le_opNorm w
      gcongr
      · apply h₁.trans
        gcongr
        exact le_max_left ..
      · exact h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    _ = _ := by rw [mul_add, ← mul_assoc _ ‖w‖ ‖y‖]

/-! ## Scale bounds -/

open Years Ultra

variable [Request] [Design]

section
variable [Moment]

/-- Bound on boost parameter. -/
private def maxBoost (r : ℝ) := width / (M*r^5)

private structure Slack (r : ℝ) : Prop where
  m_pos : 0 < m
  M_pos : 0 < M
  r_pos : 0 < r
  low : M ≤ r^10
  high : r ≤ 1/10
  narrow : width ≤ M^4

namespace Slack
variable {r : ℝ} (s : Slack r)
include s

private lemma one : r ≤ 1 := s.high.trans (by norm_num)

private lemma low' : M ≤ r := s.low.trans (pow_le_of_le_one s.r_pos.le s.one (by decide))

private lemma pos : 0 < width := div_pos s.m_pos (Real.sqrt_pos.mpr s.M_pos)

private lemma tiny : M*r^8 ≤ r :=
  (mul_le_of_le_one_right s.M_pos.le (pow_le_one₀ s.r_pos.le s.one)).trans s.low'

private lemma maxBoost_le : maxBoost r ≤ M*r^8 := by
  have h := s.r_pos
  have hp := s.M_pos
  unfold maxBoost
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ M^4 := s.narrow
    _ = M^2 * M^2 := by ring
    _ ≤ M^2 * (r^10)^2 := by gcongr; exact s.low
    _ ≤ M^2 * r^13 := by
      rw [← pow_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_of_le_one h.le s.one (by decide)
    _ = _ := by ring

private lemma raw_le : width / r ≤ M*r^8 := by
  refine le_trans ?_ s.maxBoost_le
  have h := s.r_pos
  have hp := s.M_pos
  unfold maxBoost
  exact div_le_div_of_nonneg_left s.pos.le (by positivity)
    ((mul_le_of_le_one_right hp.le (pow_le_one₀ h.le s.one)).trans s.low')

private lemma fits : maxBoost r ≤ m / M^3 := by
  have h := s.r_pos
  have hp := s.M_pos
  rw [maxBoost, width, div_div]
  apply div_le_div_of_nonneg_left s.m_pos.le (by positivity)
  rw [show M^3 = M * (M * M) by ring]
  have hs : M ≤ √M := (Real.le_sqrt hp.le hp.le).mpr
    (pow_le_of_le_one hp.le (s.low'.trans s.one) (by decide))
  have h₅ : M ≤ r^5 := s.low.trans (pow_le_pow_of_le_one h.le s.one (by decide))
  gcongr

private lemma remainder_bound {C : ℝ} (h : C ≤ r⁻¹ / 4)
    (w : Knob) (hw : ‖w‖ ≤ maxBoost r) (x y : ChargeVec)
    (hy : ‖y‖ ≤ 2) (hd : ‖y - x‖ ≤ 2 * (M*r^8)) :
    C * ‖w‖ * (‖w‖ * ‖y‖ + ‖y - x‖) ≤ width * r^2 := by
  have hr := s.r_pos
  have hp := s.M_pos
  have hn := (norm_nonneg w).trans hw
  have hw' := hw.trans s.maxBoost_le
  calc
    _ ≤ r⁻¹/4 * maxBoost r * (M*r^8 * 2 + 2*(M*r^8)) := by gcongr
    _ = _ := by unfold maxBoost; field_simp; ring

end Slack

private def base (q : ChargeVec) : ChargeVec := (q.1, q.2.1, 0)

private lemma near [Dial] {r q0 q} (s : Slack r) (hq : Responsive r q0 q)
    {k : Knobs} (hk : k ∈ ball) :
    ‖q k‖ ≤ 2 ∧ ‖q k - base q0‖ ≤ 2 * (M*r^8) := by
  have hm := mul_pos s.M_pos s.r_pos
  have hj : ‖q0.2.1‖ ≤ 1 := by
    apply (norm_le_rad _).trans
    refine le_trans (sub_nonneg.mp (?_ : 0 ≤ |q0.1| - rad q0.2.1)) hq.energy
    exact hm.le.trans hq.gap
  have one := s.tiny.trans s.one
  have h0 : ‖q0‖ ≤ 1 :=
    max_le hq.energy (max_le hj (hq.tail.trans one))
  have hd := (hq.raw k hk).trans s.raw_le
  have hb : ‖q0 - base q0‖ ≤ M*r^8 := by
    change max ‖q0.1 - q0.1‖ (max ‖q0.2.1 - q0.2.1‖ ‖q0.tail - 0‖) ≤ _
    simpa only [sub_self, sub_zero, norm_zero, max_eq_right (norm_nonneg _)] using hq.tail
  constructor
  · exact (norm_le_norm_sub_add (q k) q0).trans
      ((add_le_add (hd.trans one) h0).trans_eq one_add_one_eq_two)
  · rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ q0 _).trans (add_le_add hd hb)

/-! ## Calibrated boost -/

private abbrev Six := EuclideanSpace ℝ (Fin 6)

private def tall (r : ℝ) := width / r^3

private lemma tall_pos {r} (s : Slack r) : 0 < tall r :=
  div_pos s.pos (pow_pos s.r_pos _)

private lemma calibrated (hg : g.Valid R) {r} (s : Slack r) (q0 : ChargeVec)
    (gap : M * r ≤ |q0.1| - rad q0.2.1)
    (J : Six ≃L[ℝ] Knob) (hJ : ‖J.toContinuousLinearMap‖ ≤ r⁻¹ / 2) :
    ∃ W : Six → Knob, Continuous W ∧
      (∀ v, ‖v‖ ≤ 1 → ‖W v‖ ≤ maxBoost r) ∧
      (∀ v, (g.lin (W v) (base q0)).tail = tall r • J v) := by
  have hp := s.M_pos
  have hr := s.r_pos
  have hc := mul_pos hp hr
  obtain ⟨H, hlin, hb⟩ := calibrator hg (base q0) hc gap
  refine ⟨fun v => H.symm (tall r • J v), H.symm.continuous.comp
    ((continuous_const (y := tall r)).smul J.continuous), ?_,
    fun v => (hlin _).trans (H.apply_symm_apply _)⟩
  intro v hv
  apply le_of_mul_le_mul_left _ hc
  apply (hb _).trans
  rw [H.apply_symm_apply, norm_smul_of_nonneg (tall_pos s).le]
  calc
    _ ≤ 2 * (tall r * (r⁻¹/2 * 1)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (tall_pos s).le)
        zero_le_two
      exact (J.toContinuousLinearMap.le_opNorm v).trans
        (mul_le_mul hJ hv (norm_nonneg _) (by positivity))
    _ = _ := by unfold tall maxBoost; field_simp

/-! ## Extra degree row -/

private abbrev LMap := (ℝ × V 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)
private abbrev JMap := Six ≃L[ℝ] Knob

private def row (r : ℝ) (L : LMap) (J : JMap) (z : ChargeVec) : Extra :=
  (width⁻¹ • L z.core, (tall r)⁻¹ • J.symm z.tail)

private lemma row_cont (r : ℝ) (L : LMap) (J : JMap) : Continuous (row r L J) := by
  unfold row ChargeVec.core ChargeVec.tail
  fun_prop

private lemma row_zero {r : ℝ} {L : LMap} {J : JMap} {z}
    (s : Slack r) (hz : row r L J z = 0) : z = 0 := by
  simp [row, s.pos.ne', (tall_pos s).ne'] at hz
  have h₁ := congrArg Prod.fst hz.1
  have h₂ := congrArg Prod.snd hz.1
  exact Prod.ext h₁ (Prod.ext h₂ hz.2)

private lemma row_bound {r} (s : Slack r)
    {L : LMap} (hL : ‖L.toContinuousLinearMap‖ ≤ 1/r)
    {J : JMap} (hJ : ‖J.symm.toContinuousLinearMap‖ ≤ 1/r)
    (z dest : ChargeVec) (k : Extra)
    (hd : ‖width⁻¹ • L dest.core - k.1‖ ≤ 1/10)
    (hc : ‖z.core - dest.core‖ ≤ width * r^2)
    (ht : ‖z.tail - tall r • J k.2‖ ≤ width * r^2 + width / r) :
    ‖row r L J z - k‖ < 1 := by
  have hp := s.pos
  have hr := s.r_pos
  have h := tall_pos s
  rw [Prod.norm_def]
  apply max_lt
  · calc
      _ ≤ ‖width⁻¹ • L z.core - width⁻¹ • L dest.core‖ + ‖width⁻¹ • L dest.core - k.1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ width⁻¹ * ((1/r) * (width * r^2)) + 1/10 := by
        rw [← smul_sub, ← map_sub, norm_smul_of_nonneg (by positivity)]
        exact add_le_add (mul_le_mul_of_nonneg_left
          ((L.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul hL hc (norm_nonneg _) (by positivity))) (by positivity)) hd
      _ = r + 1/10 := by field_simp
      _ < 1 := by linarith only [s.high]
  · calc
      _ = ‖(tall r)⁻¹ • J.symm (z.tail - tall r • J k.2)‖ := by
        rw [map_sub, map_smul, J.symm_apply_apply, smul_sub, inv_smul_smul₀ h.ne']
        rfl
      _ ≤ (tall r)⁻¹ * ((1/r) * (width * r^2 + width / r)) := by
        rw [norm_smul_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          ((J.symm.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul hJ ht (norm_nonneg _) (by positivity))) (by positivity)
      _ = r^4 + r := by unfold tall; field_simp
      _ < 1 := by
        have : r^4 ≤ r := pow_le_of_le_one hr.le s.one (by decide)
        linarith only [this, s.high]

omit [Request] [Design] [Moment] in
private lemma split_error (z z' err : ChargeVec) {b c : ℝ}
    (he : err.core = 0) (h : ‖z - z' - err‖ ≤ b) (h' : ‖z'‖ ≤ c) :
    ‖z.core - z'.core‖ ≤ b ∧ ‖z.tail - err.tail‖ ≤ b+c := by
  constructor
  · rw [← sub_zero (z.core - _), ← he]
    change ‖(z - z' - err).core‖ ≤ b
    rw [Prod.norm_def, Prod.norm_def (z - z' - err).2] at h
    exact max_le (max_le_iff.mp h).1 (max_le_iff.mp (max_le_iff.mp h).2).1
  · have hz : ‖z - err‖ ≤ b+c := by
      rw [← sub_add_cancel (z - err) z', sub_right_comm]
      exact (norm_add_le ..).trans (add_le_add h h')
    rw [Prod.norm_def, Prod.norm_def (z - err).2] at hz
    exact (max_le_iff.mp (max_le_iff.mp hz).2).2

private lemma row_exists [Dial] (hg : g.Valid R)
    {t C} (hr : Remainder g t C)
    {r} (s : Slack r) (ht : r ≤ t) (hc : C ≤ r⁻¹ / 4)
    (J : JMap) (hJ : ‖J.toContinuousLinearMap‖ ≤ r⁻¹ / 2)
    (hJ' : ‖J.symm.toContinuousLinearMap‖ ≤ 1/r)
    {q0 q} (hq : Responsive r q0 q) (hcont : ContinuousOn q ball) :
    ∃ f : Knobs → Extra, ContinuousOn f ball ∧
      (∀ k ∈ ball, ‖f k - k.2.2‖ < 1) ∧
      ∀ k ∈ ball, f k = 0 → ∃ w, Small w ∧ g.act w (q k) = q0 := by
  obtain ⟨L, hL, hd⟩ := hq.response
  obtain ⟨W, hW, hw, he⟩ := calibrated hg s q0 hq.gap J hJ
  let w (k : Knobs) := W k.2.2.2
  have hb k (hk : k ∈ ball) : ‖w k‖ ≤ maxBoost r := by
    have h := mem_closedBall_zero_iff.mp hk
    rw [Prod.norm_def, Prod.norm_def k.2, Prod.norm_def k.2.2,
      max_le_iff, max_le_iff, max_le_iff] at h
    exact hw _ h.2.2.2
  have hb' k (hk : k ∈ ball) : ‖w k‖ ≤ t :=
    (hb k hk).trans (s.maxBoost_le.trans (s.tiny.trans ht))
  refine ⟨fun k => row r L J (g.act (w k) (q k) - q0), ?_, ?_, ?_⟩
  · have hwc : Continuous w := hW.comp continuous_snd.snd.snd
    have hac : ContinuousOn (fun k => g.act (w k)) ball := by
      intro k hk
      exact ((hr _ (hb' k hk)).1.comp hwc.continuousAt).continuousWithinAt
    exact (row_cont ..).comp_continuousOn ((hac.clm_apply hcont).sub continuousOn_const)
  · intro k hk
    obtain ⟨hy, hx⟩ := near s hq hk
    have hrem : ‖(g.act (w k) (q k) - q0) - (q k - q0) - g.lin (w k) (base q0)‖ ≤
        width * r^2 := by
      rw [sub_sub_sub_cancel_right]
      exact ((hr _ (hb' k hk)).2 _ _).trans
        (s.remainder_bound hc _ (hb k hk) _ _ hy hx)
    obtain ⟨h₁, h₂⟩ := split_error _ _ _ (hg.core (w k) (base q0) rfl) hrem (hq.raw k hk)
    refine row_bound s hL hJ' _ _ _ (hd k hk) h₁ ?_
    rw [← he]
    exact h₂
  · intro k hk hz
    exact ⟨w k, (hb k hk).trans s.fits, sub_eq_zero.mp (row_zero s hz)⟩

end

/-- Tuning conclusion under a simple scale hierarchy bound. -/
public theorem tune_aux [Dial] (hg : g.Valid R) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ [Moment], width ≤ M^4 →
        ∀ r ≤ ε, ∀ q0 q, Responsive r q0 q → ContinuousOn q ball →
          ∃ f : Knobs → Extra, ContinuousOn f ball ∧
            (∀ k ∈ ball, ‖f k - k.2.2‖ < 1) ∧
            ∀ k ∈ ball, f k = 0 → ∃ w, Small w ∧ g.act w (q k) = q0 := by
  have : Nonempty JMap := by
    apply FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    simp [Six, Knob, V, Module.finrank_prod]
  obtain ⟨J⟩ := this
  obtain ⟨t, C, ht, hC, hr⟩ := remainder hg
  let A := max (C * 4) (max (‖J.toContinuousLinearMap‖ * 2) ‖J.symm.toContinuousLinearMap‖)
  have hA : 0 < A := lt_of_lt_of_le (mul_pos hC (by norm_num)) (le_max_left ..)
  refine ⟨min (min (1/10) t) A⁻¹, by positivity, ?_⟩
  intro _ narrow r hr0 q0 q hq
  obtain ⟨⟨h₀, ht₀⟩, ha⟩ := show (r ≤ 1/10 ∧ r ≤ t) ∧ r ≤ A⁻¹ from
    ⟨le_min_iff.mp (le_min_iff.mp hr0).1, (le_min_iff.mp hr0).2⟩
  have hp := M_pos
  have hl := Real.rpow_pos_of_pos hp 0.1
  have hs := hl.trans_le hq.lower
  have low : M ≤ r^10 := by
    calc
      M = (M ^ (0.1 : ℝ))^10 := by rw [← Real.rpow_mul_natCast hp.le]; norm_num
      _ ≤ _ := pow_le_pow_left₀ hl.le hq.lower 10
  have hbound : A ≤ r⁻¹ := by
    simpa using one_div_le_one_div_of_le hs ha
  obtain ⟨hc, hj⟩ := max_le_iff.mp hbound
  exact row_exists hg hr ⟨m_pos, hp, hs, low, h₀, narrow⟩ ht₀
    ((le_div_iff₀ (by norm_num)).mpr hc) J
    ((le_div_iff₀ zero_lt_two).mpr (max_le_iff.mp hj).1)
    (by simpa using (max_le_iff.mp hj).2)
    hq

end

namespace Warp
open scoped Ultra.Auction

open Charge Set Ultra
open scoped Real ContDiff

/-! ## Displacement due to boost -/

def tilt (g : Motion) (w : Knob) : cyl → cyl :=
  cylRev ∘ g.boost w ∘ cylRev

def warp (g : Motion) (w : Knob) (C : ℝ) :=
  cylShift C ∘ tilt g w

def delta (g : Motion) (w : Knob) (q : cyl) :=
  cylMap (tilt g w q) - cylMap q

variable {n : ℕ} {g : Motion} {R : ℝ} (hg : g.Valid R)

/-- Displacement pulled to coordinates, parametrizing angle by a fixed map. -/
def shift (g : Motion) (f : V n → sph 2) (w : Knob) (p : V (n + 1)) :=
  delta g w (p 0, f (sp p))

variable {f : V n → sph 2}
include hg

lemma smooth {x : Knob × V (n + 1)} (hw : ‖x.1‖ < R)
    (hf : CdAt (flat n) (sph 2) ∞ f (sp x.2)) :
    ContDiffAt ℝ ∞ (Function.uncurry (shift g f)) x := by
  let A := flat 3 ×ᵐ flat 3
  let P := A ×ᵐ flat (n + 1)
  have ht : CdAt P line ∞ (fun y => y.2 0) x :=
    (cdAt_iff_contDiffAt P line).mpr ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).contDiffAt
  have hs : CdAt P (flat n) ∞ (fun y => sp y.2) x :=
    (cdAt_iff_contDiffAt P (flat n)).mpr (contDiff_sp.comp contDiff_snd).contDiffAt
  have hx : CdAt P A ∞ Prod.fst x := (cdAt_iff_contDiffAt P A).mpr contDiffAt_fst
  have q := ht.prodMk (hf.comp _ hs)
  have y := hx.prodMk (cd_cylRev.cdAt.comp _ q)
  have z := (hg.boost_cd.cdAt ?_).comp _ y
  · exact (cdAt_iff_contDiffAt P (flat 4)).mp
      ((cd_cylMap.cdAt.comp _ (cd_cylRev.cdAt.comp _ z)).sub (cd_cylMap.cdAt.comp _ q))
  · exact (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨mem_ball_zero_iff.mpr hw, trivial⟩

omit hg in
lemma add_time (s : ℝ) (q : cyl) : cylMap (cylShift s q) = cylMap q + tx s 0 := by
  simp [cylMap, cylShift, ← tx_add]

lemma repeats {w : Knob} (hw : ‖w‖ < R) (q : cyl) :
    delta g w (cylShift (2*π) q) = delta g w q := by
  have e : tilt g w (cylShift (2*π) q) = cylShift (2*π) (tilt g w q) := by
    simp only [tilt, Function.comp_apply]
    have h := hg.periodic w hw (cylRev (cylShift (2*π) q))
    rw [show cylShift (2*π) (cylRev (cylShift (2*π) q)) = cylRev q by
      simp [cylRev, cylShift]] at h
    rw [h]
    simp [cylShift, cylRev]
  simp only [delta, e, add_time, add_sub_add_right_eq_sub]

lemma periodic {w : Knob} (hw : ‖w‖ < R) (z : V n) (k : ℕ) :
    Function.Periodic (fun t => jnorm k (shift g f w) (tx t z)) (2*π) := by
  intro t
  dsimp only
  rw [show tx (t + 2*π) z = tx t z + tx (2*π) 0 by rw [← tx_add, add_zero],
    ← jnorm_comp_add_right]
  congr 1
  funext p
  simp only [shift, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero]
  exact repeats hg hw (p 0, _)

lemma tilt_zero (q : cyl) : tilt g 0 q = q := by simp [tilt, hg.boost_zero, cylRev_rev]

lemma compact {K : Set (V (n + 1))} (hK : IsCompact K)
    (hf : ∀ p ∈ K, CdAt (flat n) (sph 2) ∞ f (sp p))
    (w : Hy Knob) (A : Hy ℝ)
    (hw : ‖w‖ ≺ 1) (hA : ‖w‖ ≺ A) (hp : Ev (0 < A)) (k : ℕ) :
    Ev (∀ p ∈ K, jnorm k (shift g f w) p ≤ A) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun h => ?_
  have hx : PairAt Budget.base k ‖w‖ (fun _ => w) (fun _ => 0) p p :=
    .const (Budget.bound_base.mpr hw.bound) (.const _)
      (by simpa using (show ‖w‖ ≲[Budget.base] ‖w‖ from .refl _))
  have hy := hx.prodMk (.refl (.of_compact hK (fun _ _ => contDiffAt_id) h))
  have hm := half_pos hg.pos
  have hr : Ev (‖w‖ ≤ R/2) := by aprice [hw, hm]
  have hz : PairAt Budget.base k ‖w‖ (shift g f w) (shift g f 0) p p :=
    hy.map_compact (q := Function.uncurry (shift g f)) ((isCompact_closedBall 0 (R/2)).prod hK)
      (fun _ h => (smooth hg ((mem_closedBall_zero_iff.mp h.1).trans_lt (half_lt_self hg.pos))
        (hf _ h.2)).of_le (by exact_mod_cast WithTop.coe_le_coe.mpr le_top))
      ((hr.and h).mono fun h => ⟨mem_closedBall_zero_iff.mpr h.1, h.2⟩)
      (h.mono fun h => ⟨Metric.mem_closedBall_self hm.le, h⟩)

  have hn := ((Budget.bound_base.mp hz.sub_jet.bound).trans_strict hA).lt
  filter_upwards [hp, hn] with i ha hi
  simp only [show ∀ z, shift g f 0 z = 0 by simp [shift, delta, tilt_zero hg],
    sub_zero, abs_of_pos ha] at hi
  exact (le_abs_self _).trans hi.le

lemma estimate {D : Set (V n)} (hD : IsCompact D)
    (hf : ∀ y ∈ D, CdAt (flat n) (sph 2) ∞ f y)
    (w : Hy Knob) (A : Hy ℝ)
    (hw : ‖w‖ ≺ 1) (hA : ‖w‖ ≺ A) (hp : Ev (0 < A)) (k : ℕ) :
    Ev (∀ p : V (n + 1), sp p ∈ D → jnorm k (shift g f w) p ≤ A) := by
  let K := Function.uncurry tx '' (Icc 0 (0 + 2*π) ×ˢ D)
  have hk : IsCompact K := (isCompact_Icc.prod hD).image (txCLE n).continuous
  have h := compact hg hk ?_ w A hw hA hp k (f:=f)
  · have hr : Ev (‖w‖ < R) := by aprice [hw, hg.pos]
    filter_upwards [hr, h] with _ hr h p hp
    obtain ⟨m, ht, _⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (p 0) 0
    have e := (periodic (f:=f) hg hr (sp p) k).sub_zsmul_eq (x:=p 0) m
    rw [tx_sp] at e
    rw [←e]
    exact h _ ⟨(_, _), ⟨Ico_subset_Icc_self ht, hp⟩, rfl⟩
  · rintro _ ⟨z, h, rfl⟩
    simpa [Function.uncurry] using hf _ h.2

omit hg in
lemma chart_back (q : cyl) (p : V 3) :
    (cyl.chart q).symm p = (p 0, (sph.stereo (sph.side q.2)).symm (sp p)) := by
  have e : (vprod 1 2).symm p = ((fun _ => p 0), sp p) := by
    ext i <;> fin_cases i <;> rfl
  unfold cyl
  rw [chart_prod_symm_apply, e]
  rfl

omit hg in
lemma chart_here (q : cyl) :
    cyl.chart q q = tx q.1 (sph.stereo (sph.side q.2) q.2) := by
  funext i; fin_cases i <;> rfl

lemma charts (w : Hy Knob) (A : Hy ℝ)
    (hw : ‖w‖ ≺ 1) (hA : ‖w‖ ≺ A) (hp : Ev (0 < A)) (k : ℕ) :
    Ev (∀ q : cyl,
      jnorm k (delta g w ∘ (cyl.chart q).symm) (cyl.chart q q) ≤ A) := by
  let f (b) := sph.stereo (n:=2) b
  let K (b) : Set (sph 2) := {x | 1 ≤ sph.denom b x.1}
  have e (b : Bool) :
      Ev (∀ p, sp p ∈ f b '' K b → jnorm k (shift g (f b).symm w) p ≤ A) := by
    have hK := (isClosed_le continuous_const
      (((sph.contDiff_denom b ∞).continuous).comp continuous_subtype_val)).isCompact
      (s:=K b)
    have h : K b ⊆ (f b).source := fun _ hx => (zero_lt_one.trans_le hx).ne'
    exact estimate hg (hK.image_of_continuousOn ((f b).continuousOn.mono h))
      (fun _ _ => (sph.isChart b ∞).symm_cdAt trivial) w A hw hA hp k
  filter_upwards [Filter.eventually_all.mpr e] with _ E q
  let b := sph.side q.2
  have : delta g w ∘ (cyl.chart q).symm = shift g (f b).symm w := by
    funext p
    rw [Function.comp_apply, chart_back]
    rfl
  rw [this, chart_here]
  apply E b
  rw [sp_tx]
  exact ⟨q.2, sph.denom_side _, rfl⟩

/-! ## Inverse displacement -/

section
omit hg

def dir (x : V 3) : sph 2 :=
  if h : 0 < rad x then ⟨(rad x)⁻¹ • x, rad_eq_one.mp (by
    rw [rad_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne'])⟩ else sph.pole true

lemma dir_unit (x : sph 2) : dir x.1 = x := by
  apply Subtype.ext
  rw [dir, dite_eq_left (by rw [rad_eq_one.mpr x.2]; norm_num)]
  simp [rad_eq_one.mpr x.2]

lemma dir_cd (x : V 3) (hx : x ∈ range (Subtype.val : sph 2 → V 3)) :
    CdAt (flat 3) (sph 2) ∞ dir x := by
  have hr : 0 < rad x := by obtain ⟨x, rfl⟩ := hx; rw [rad_eq_one.mpr x.2]; norm_num
  have h := contDiffAt_rad (k:=∞) (show x ≠ 0 from by rintro rfl; simp at hr)
  rw [sph.cdAt_iff_incl, cdAt_iff_contDiffAt]
  refine ((h.inv hr.ne').smul contDiffAt_id).congr_of_eventuallyEq ?_
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hr)] with y hy
  rw [Function.comp_apply, dir, dite_eq_left hy]
  rfl

def disp (g : Motion) (w : Knob) (C : ℝ) (p : V 4) :=
  shift g dir (-w) (p + tx (-C) 0)

def adjust (g : Motion) (w : Knob) (C : ℝ) : cyl → cyl :=
  cylShift C ∘ tilt g (-w) ∘ cylShift (-C)

lemma plus (q : cyl) (w : Knob) (C : ℝ) :
    cylMap q + disp g w C (cylMap q) = cylMap (adjust g w C q) := by
  have e : disp g w C (cylMap q) = delta g (-w) (cylShift (-C) q) := by
    simp [disp, shift, cylMap, sp_add, dir_unit, cylShift]
  simp only [e, delta, adjust, Function.comp_apply, add_time]
  have ht : (tx (-C) 0 : V 4) = -tx C 0 := by
    rw [eq_neg_iff_add_eq_zero, ←tx_add]; simp
  rw [ht]; abel

lemma mem_range (q : cyl) (C : ℝ) :
    sp (cylMap q + tx (-C) 0) ∈ range (Subtype.val : sph 2 → V 3) := by
  rw [cylMap, sp_add, sp_tx, sp_tx, add_zero]
  exact ⟨q.2, rfl⟩

end

lemma cancel {w : Knob} (hw : ‖w‖ < R) (C : ℝ) (q : cyl) :
    warp g w C (cylShift (-C) (adjust g w C q)) = q := by
  have h : Function.LeftInverse (cylShift C) (cylShift (-C)) :=
    fun _ => by simp [cylShift]
  have h' : Function.LeftInverse (cylShift (-C)) (cylShift C) :=
    fun _ => by simp [cylShift]
  simp only [warp, adjust, tilt, Function.comp_apply]
  rw [h', cylRev_rev, hg.cancel _ hw, cylRev_rev, h]

lemma cover {w : Knob} (hw : ‖w‖ < R) (C : ℝ)
    (hd : ∀ q : cyl, ‖disp g w C (cylMap q)‖ ≤ 2)
    (n : sph 2) : ∃ q : cyl, |q.1-C| ≤ 2 ∧ g.boost w q = (C, n) := by
  refine ⟨_, ?_, hg.cancel _ hw (C, n)⟩
  have e := congrFun (plus (g:=g) (0, n) w C) 0
  simp [adjust, cylRev, cylShift, cylMap, tilt] at e
  have h := (norm_le_pi_norm _ 0).trans (hd (0, n))
  simp only [cylMap, e, Real.norm_eq_abs] at h
  rwa [neg_add_eq_sub, abs_sub_comm] at h

variable [Request] [Design]

lemma correct [Moment] {w : Knob} (hw : ‖w‖ < R) (C : ℝ)
    (hs : m ^ (0.01 : ℝ) ≤ 2)
    (hd : ∀ q : cyl, jnorm (Request.k + 20) (disp g w C) (cylMap q) ≤ m ^ (0.01 : ℝ)) :
    Correct g C w (warp g w C) := by
  obtain ⟨z, hb⟩ := hg.warp w hw
  constructor
  · exact ⟨_, (isWarp_cylShift C).comp hb.rev⟩
  · rintro rfl
    funext q; simp [warp, tilt_zero hg]
  · refine ⟨disp g w C, hd, ?_, ?_, ?_⟩
    · intro q
      refine ContDiffAt.comp _ (f := fun x => (-w, x + tx (-C) 0))
        (g := Function.uncurry (shift g dir)) ?_
        (contDiffAt_const.prodMk (contDiffAt_id.add contDiffAt_const))
      exact smooth hg (by simpa using hw) (dir_cd _ (mem_range ..))
    · intro q
      dsimp
      rw [plus, cylMap, sp_tx]
      exact (adjust g w C q).2.property
    · intro q q' e
      rw [plus] at e
      rw [injective_cylMap e, cancel hg hw]
  · intro S W D h hc
    have h' (n : sph 2) : (C, n) ∈ (W.remark (g.boost w)).dom D := by
      obtain ⟨q, hq, e⟩ := cover hg hw C
        (fun q => (norm_le_jnorm ..).trans ((hd q).trans hs)) n
      rw [Wall.remark_dom]
      exact ⟨q, hc q hq, e⟩
    rw [warp, tilt, Wall.remark_comp, ← Wall.reverse_remark, hg.charges_flip (h.remark hb) C h',
      hg.charges_boost h C hc w hw]

lemma both [Scene] (C : Hy ℝ) (w : Hy Knob) (hw : Ev (Small w)) :
    Ev (Correct g C w (warp g w C)) ∧ ∀ k, Ev (Tiny C (warp g w C) k) := by
  unfold Small at hw
  have hm : ‖w‖ ≺ 1 := by price [hw]
  constructor
  · have e : ‖w‖ ≺ m ^ (0.01 : ℝ) := by price [hw]
    have he := estimate hg (isCompact_range continuous_subtype_val) dir_cd (-w) (m ^ (0.01 : ℝ))
      (by simpa using hm) (by simpa using e) (by price []) (Request.k + 20)
    have hr : Ev (‖w‖ < R) := by aprice [hm, hg.pos]
    have hs : Ev (m ^ (0.01 : ℝ) ≤ 2) := by price []
    filter_upwards [hr, hs, he] with _ hr hs he
    refine correct hg hr C hs fun q => ?_
    unfold disp
    rw [jnorm_comp_add_right]
    exact he _ (mem_range ..)
  · intro k
    have e : ‖w‖ ≺ m / M ^ 4 := by price [hw]
    refine (charts hg w _ hm e (by price []) k).mono fun h q => ?_
    dsimp only
    refine le_trans (le_of_eq ?_) (h q)
    congr 1
    funext x
    simp only [warp, Function.comp_apply, add_time, delta]
    abel

end Warp

open Ultra in
public theorem accord [Request] [Design] [Scene] : API where
  tune hg _ := by
    obtain ⟨ε, hε, h⟩ := tune_aux hg
    have hm : Ev (width ≤ M ^ 4) := by unfold width; price []
    exact ⟨ε, hε, hm.mono fun hw => h hw⟩
  warp hg C w hw := ⟨_, Warp.both hg C w hw⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sky.Accord.accord

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Accord

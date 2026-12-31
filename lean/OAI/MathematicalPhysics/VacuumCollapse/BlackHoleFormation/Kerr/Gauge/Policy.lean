module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Feed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Raw

/-!
# Driving the nonlinear evolution

Unlike the linear law on *errors* there is nonlinear feedback
from one period to the next. `Policy.curve` is the actual Kerr
parameter history, `Policy.drive` the threading gauge prescription
for a prospective solution, given the full fields (as a functional).
For purposes of local existence even if the requisite smallness fails,
we extend the functionals smoothly in Kerr parameters by clipping.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section

open SmoothBranching
open SmoothBranching.CEFE Kerr.Thread SmoothBranching.CEFE.Thread
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

lemma applyT_vel (z : V 4) (A : Frm TAlg) :
    applyT (Local.vel z) A = ∑ i, X z i • A i := by
  rw [Fin.sum_univ_succ, X_zero, one_smul, Fin.sum_univ_three]
  rfl

namespace Policy

/-- Smooth clipping well inside the good model range. -/
def clip (p : V 4) : V 4 := fun i =>
  Real.smoothTransition (2 - 40000 * (p i)^2) * p i

lemma clip_cd : ContDiff ℝ ∞ clip :=
  contDiff_pi.mpr fun i =>
    let f := contDiff_apply ℝ ℝ i (n := ∞)
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (f.pow 2)))).mul f

lemma clip_eq {p : V 4} (h : ‖p‖ < 1/1000) : clip p = p := by
  funext i
  have : (p i)^2 ≤ ((1:ℝ)/1000)^2 := sq_le_sq.mpr <|
    (show |p i| ≤ ‖p‖ from norm_le_pi_norm p i).trans (h.le.trans (le_abs_self _))
  rw [clip, Real.smoothTransition.one_of_one_le (by linarith only [this]), one_mul]

lemma clip_small (p : V 4) : ‖clip p‖ < 1/100 := by
  have h0 : 0 < (1:ℝ)/100 := by norm_num
  refine (pi_norm_lt_iff h0).mpr fun i => ?_
  rw [Real.norm_eq_abs, clip]
  rcases lt_or_ge |p i| (1/100) with h|h
  · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)) h
  · have h' := sq_le_sq.mpr ((abs_of_pos h0).le.trans h)
    rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h']), zero_mul, abs_zero]
    exact h0

variable [Ctrl]

@[expose] def background (p z : V 4) := (Model.raw (clip p) z).A

@[expose] def sample (f : V 4 → Raw) (t : ℝ) (p : V 4) :=
  snapshot (fun z => (f z).A - background p z) t

variable (p₀ : V 4) (f : V 4 → Raw)

/-- Kerr parameter history. -/
@[expose] def curve : ℝ → V 4 :=
  interpolate p₀ fun t p => Ctrl.measure (sample f t p)

@[expose] def snap (t : ℝ) := sample f t (curve p₀ f t)

/-- Feedback term, supported during the bumps. -/
def kick (z : V 4) : TAlg :=
  let T := tick (current (z 0))
  feed (z 0 - T) z (snap p₀ f T)

/-- Gauge prescription. -/
@[expose] def drive (z : V 4) : TAlg :=
  (∑ i, X z i • background (curve p₀ f (z 0)) z i) + kick p₀ f z

lemma curve_start {t : ℝ} (h : t ≤ 1) : curve p₀ f t = p₀ :=
  interpolate_zero _ _ h

lemma curve_cd : ContDiff ℝ ∞ (curve p₀ f) :=
  interpolate_cd _ _

lemma deriv_curve_ev (i : ℕ) {t : ℝ} (h : t ∈ Icc (tick i) (tick i + 32)) :
    deriv (curve p₀ f) =ᶠ[𝓝 t] fun u =>
      bump (u - tick i) • Ctrl.measure (snap p₀ f (tick i)) := by
  have he : curve p₀ f =ᶠ[𝓝 t] fun u =>
      curve p₀ f (tick i) + ramp (u - tick i) • Ctrl.measure (snap p₀ f (tick i)) :=
    interpolate_ev _ _ i h
  refine he.deriv.trans (Eventually.of_forall fun u => ?_)
  exact (ramp_update_deriv _ u ..).deriv

lemma drive_start {z : V 4} (hp : ‖p₀‖ < 1/1000) (ht : z 0 ≤ 1) :
    drive p₀ f z = applyT (Local.vel z) (Model.raw p₀ z).A := by
  have hk : kick p₀ f z = 0 :=
    feed_zero_time (.inl ((sub_le_self _ (tick_nonneg _)).trans ht)) _ _
  rw [drive, hk, add_zero, applyT_vel, curve_start _ _ ht, background, clip_eq hp]

lemma kick_ev (i : ℕ) {z : V 4} (h : z 0 ∈ Icc (tick i) (tick i + 32)) :
    kick p₀ f =ᶠ[𝓝 z] fun y =>
      feed (y 0 - tick i) y (snap p₀ f (tick i)) := by
  refine mem_of_superset ((continuous_apply 0).continuousAt (overlap_mem h)) ?_
  intro y hy
  refine splice (fun k => feed (y 0 - tick k) y (snap p₀ f (tick k))) ?_ hy.1 hy.2
  intro j hl hu
  rw [feed_zero_time (.inr (by linarith only [hl])),
    feed_zero_time (.inl (by rw [tick_succ]; linarith only [hu]))]

lemma kick_fresh (i : ℕ) {z : V 4} (h : z 0 ∈ Icc (tick i) (tick i + 32))
    (hfresh : z 0 - 1/2 < tick i) :
    kick p₀ f =ᶠ[𝓝 z] fun _ => 0 := by
  refine (kick_ev p₀ f i h).trans ?_
  have : z 0 < tick i + 1 := by linarith only [hfresh]
  filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds this)] with y hy
  exact feed_zero_time (.inl (sub_le_iff_le_add'.mpr hy.le)) _ _

/-- If the drive is achieved and clipping inactive, the law holds. -/
lemma play (i : ℕ) {z : V 4} (h : z 0 ∈ Icc (tick i) (tick i + 32))
    (hpast : ‖curve p₀ f (tick i)‖ < 1/1000)
    (hnow : ‖curve p₀ f (z 0)‖ < 1/1000)
    (hd : ∀ᶠ y in 𝓝 z, applyT (Local.vel y) (f y).A = drive p₀ f y) :
    ∀ᶠ y in 𝓝 z, Play
      (fun w => (f w).A - (Model.raw (curve p₀ f (w 0)) w).A)
      (deriv (curve p₀ f)) (tick i) y := by
  have he : snapshot (fun w => (f w).A - (Model.raw (curve p₀ f (w 0)) w).A) (tick i) =
      snap p₀ f (tick i) := by
    funext y j
    unfold snap sample background snapshot
    dsimp only
    rw [tx_zero, clip_eq hpast]
  have ht : ContinuousAt (fun w => w 0) z := (continuous_apply 0).continuousAt
  filter_upwards [hd, kick_ev p₀ f i h, ht.eventually (deriv_curve_ev p₀ f i h),
    ((curve_cd p₀ f).continuous.continuousAt.comp ht).norm.eventually (gt_mem_nhds hnow)]
    with y hd' hk hr hq
  rw [Play, he]
  refine ⟨hr, ?_⟩
  change ‖curve p₀ f (y 0)‖ < 1/1000 at hq
  rw [applyT_vel, drive, background, clip_eq hq, hk] at hd'
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [hd', add_sub_cancel_left]

end Policy

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

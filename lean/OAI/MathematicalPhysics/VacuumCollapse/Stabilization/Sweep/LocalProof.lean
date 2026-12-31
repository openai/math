module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SweepStage
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.Wave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Local oscillatory integrals in a periodic chamber

* A field on a small ball, fast with its jets and negligible with its
  jets outside a quarter of the radius, can be extended from the half
  ball to give a periodic field with good support and negligibility.
  Cut off (radius and its inverse have polynomial bounds) and wrap.
* Localization of integrals of periodic fields concentrated on a ball
  modulo periods: translate the period brick to center it at the ball,
  then control the integral on the difference.
* Nonstationary phase for an integral on such a ball, with amplitude
  estimates on the ball itself and phase suppression on its outer
  part. Cutting inside the ball (retaining the half ball) costs
  negligibly. By the central derivative bound from below and slow jet
  control, the phase is nonstationary throughout. Apply the weak
  smallness method from `Wave` to a periodization, then localize the
  integral as above.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set Filter MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open scoped Topology Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

local notation "P4" => V 4

/-! ## Localizing brick integrals to a ball -/
section
open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma brick_add_left {u : Ground E} {P : ℝ}
    (ht : Function.Periodic u P) (hs : u.Per univ) (hc : ContDiff ℝ 1 u.uncurry) (a : P4) :
    (∫ x in brick 0 P, u.uncurry (a + x)) = ∫ x in brick 0 P, u.uncurry x := by
  have hz (b : P4) :
      HasFDerivAt (fun c => ∫ x in brick 0 P, u.uncurry (c + x)) (0 : P4 →L[ℝ] E) b := by
    refine (SmoothBranching.hasFDerivAt_setIntegral_compact (brick_zero_compact P)
      (f := fun c x => u.uncurry (c + x)) (x := b) (μ := volume) (fun _ _ =>
      (hc.comp (contDiff_fst.add contDiff_snd)).contDiffAt)).congr_fderiv ?_
    ext v
    simp only [fderiv_comp_add_right]
    rw [ContinuousLinearMap.integral_apply]
    · rw [brick_eq]
      simpa only [fderiv_comp_add_left, zero_apply] using
        integral_dir (v := v) (f := fun x => u.uncurry (b + x))
          (hc.comp (contDiff_const.add contDiff_id))
          (fun i x => by
            beta_reduce
            rw [← add_assoc, uncurry_periods ht hs i])
    · exact (((hc.continuous_fderiv one_ne_zero).comp
        (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
          (brick_zero_compact P))
  simpa only [zero_add] using is_const_of_fderiv_eq_zero
    (fun x => (hz x).differentiableAt) (fun x => (hz x).fderiv) a 0

def mid (P : ℝ) : P4 := tx (P / 2) 0

theorem ball_mid {P R : ℝ} (ha : R < 1 / 2) (hb : R < P / 2) :
    Metric.closedBall (mid P) R ⊆ brick 0 P := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  constructor
  · have h : |x 0 - P / 2| < P / 2 :=
      ((norm_le_pi_norm (x - mid P) 0).trans hx).trans_lt hb
    rw [abs_lt] at h
    constructor <;> linarith
  · have := (norm_sp_le (x - mid P)).trans (hx.trans ha.le)
    simpa [sp_sub, mid, cube] using this

lemma coord {x p : ℝ} (hx : |x| ≤ p / 2) (n : ℤ) : |x| ≤ |x + n * p| := by
  by_cases hn : n = 0
  · simp [hn]
  have hone : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hlo : p ≤ |n * p| := by
    rw [abs_mul]
    exact (le_abs_self p).trans (le_mul_of_one_le_left (abs_nonneg p) hone)
  have hh : |n * p| ≤ |x + n * p| + |x| := by
    simpa using abs_sub (x + n * p) x
  linarith

lemma center_norm {x : P4} {P : ℝ} (hx : x ∈ brick 0 P)
    (n : ℤ) (k : Λ 3) :
    ‖x - mid P‖ ≤ ‖x - mid P + tx (n * P) (grid k)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  apply le_trans _ (norm_le_pi_norm _ i)
  cases i using Fin.cases with
  | zero =>
    refine coord (x := x 0 - P / 2) ?_ n
    rw [abs_le]
    constructor <;> linarith [hx.1.1, hx.1.2]
  | succ i =>
    have : |x i.succ| ≤ 1 / 2 :=
      (norm_le_pi_norm (sp x) i).trans (by simpa [cube] using hx.2)
    simpa [mid, grid] using coord this (k i)

lemma away {P R : ℝ} {x y : P4}
    (hx : x ∈ brick 0 P \ Metric.closedBall (mid P) R) :
    ¬ Near P y R (y - mid P + x) := by
  rintro ⟨n, k, h⟩
  have e : y - mid P + x + tx (n * P) (grid k) - y = x - mid P + tx (n * P) (grid k) := by
    abel
  rw [dist_eq_norm, e] at h
  exact hx.2 (by simpa only [Metric.mem_closedBall, dist_eq_norm] using
    (center_norm hx.1 n k).trans h.le)

theorem negligible_setIntegral {X E : Type*} [MeasurableSpace X] [Zoom] [Early]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Hy (Measure X)} {K : Hy (Set X)} {f : Hy (X → E)}
    (h : Ev (μ K < ⊤))
    (hsmall : ∀ ⦃x : Hy X⦄, Ev (x ∈ K) → μ.real K * ‖f x‖ ≺[poly] 1) :
    ‖∫ x in K, f x ∂μ‖ ≺[poly] 1 := by
  intro e
  have : ‖∫ x in K, f x ∂μ‖ ≲[subp] b * ‖∫ x in K, f x ∂μ‖ :=
    Budget.Bound.norm_setIntegral h fun _ hx => by ugrow [hsmall hx, e, b_poly, subp_poly]
  apply b_small
  ugrow [this, e]

/-- Replace the brick by a ball if concentrated (mod periods) there. -/
public theorem concentrate [Zoom] [Early] {P R : Hy ℝ} {y : Hy P4} {u : Hy (Ground E)}
    (hP : P ≐[subp] 1) (hp : Ev (0 < P)) (hR : R ≺[subp] 1)
    (h : Fast P u)
    (hsmall : ∀ ⦃x : Hy P4⦄, Ev (¬ Near P y R x) → ‖u.uncurry x‖ ≺[poly] 1) :
    ‖(∫ x in brick 0 P, u.uncurry x) - ∫ x in Metric.closedBall y R, u.uncurry x‖ ≺[poly] 1 := by
  let K : Hy (Set P4) := brick 0 P \ Metric.closedBall (mid P) R
  let a : Hy P4 := y - mid P
  have e : Ev (‖(∫ x in brick 0 P, u.uncurry x) - ∫ x in Metric.closedBall y R, u.uncurry x‖ =
      ‖∫ x in K, u.uncurry (a + x)‖) := by
    have hs : Ev (R < 1 / 2 ∧ R < P / 2) := by ugrow [hp, hP, hR]
    filter_upwards [hs, h.time, h.space, h.contDiff 1] with i hs ht hp hc
    have hmid : (fun x => a + x) ⁻¹' Metric.closedBall y R = Metric.closedBall (mid P) R := by
      rw [show y = a + mid P by simp [a]]
      ext x
      simp only [mem_preimage, Metric.mem_closedBall, dist_add_left]
    rw [← brick_add_left ht hp hc a,
      ← (measurePreserving_add_left volume a).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft a).measurableEmbedding u.uncurry (Metric.closedBall y R),
      hmid, ← setIntegral_sdiff measurableSet_closedBall _ (ball_mid hs.1 hs.2)]
    exact (hc.continuous.comp
      (continuous_const.add continuous_id)).continuousOn.integrableOn_compact
      (brick_zero_compact P)
  have hvol : Ev (0 ≤ volume.real K ∧ volume.real K ≤ P) := filter_all _i => by
    refine ⟨measureReal_nonneg, ?_⟩
    apply le_trans (measureReal_mono sdiff_subset (brick_zero_compact P).measure_lt_top.ne)
    rw [measureReal_def, brick_volume, ENNReal.toReal_ofReal (¡hp).le]
  have ht : Ev (volume K < ⊤) := .of_forall
    ((measure_mono sdiff_subset).trans_lt (brick_zero_compact P).measure_lt_top)
  have : ‖∫ x in K, u.uncurry (a + x)‖ ≺[poly] 1 := by
    refine negligible_setIntegral ht fun x hx => ?_
    ugrow [hsmall (x := a + x) (filter_all _i => away (¡hx)), hvol, hP, subp_poly]
  ugrow [e, this]

end

/-! ## Periodic extension of fields localized on small balls -/
section
open Stabilization.Beam

/-- Radii small even with subpower losses; cutting at this scale costs only powers. -/
public structure SmallRadius [Zoom] (R : Hy ℝ) : Prop where
  pos : Ev (0 < R)
  small : R ≺[subp] 1
  poly_size : R ≐[poly] 1

namespace SmallRadius

open SmoothBranching.Micro

def cap : ContDiffBump (0 : P4) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def cut (y : P4) (R : ℝ) (x : P4) : ℝ := cap (R⁻¹ • (x - y))

lemma cut_one {R : ℝ} {x y : P4} (hR : 0 < R) (h : dist x y ≤ R / 2) : cut y R x = 1 := by
  apply cap.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, ← dist_eq_norm]
  exact h.trans_eq (by simp [cap, div_eq_mul_inv])

lemma cut_over {R : ℝ} (hR : 0 < R) (y : P4) : Over (Metric.ball y R) (cut y R) := by
  intro x hx
  rw [Metric.mem_ball, not_lt] at hx
  have he : ∀ᶠ z in 𝓝 x, R * cap.rOut < dist z y :=
    (continuousAt_id.dist continuousAt_const).eventually
      (lt_mem_nhds ((mul_lt_of_lt_one_right hR (by norm_num [cap])).trans_le hx))
  filter_upwards [he] with z hz
  apply cap.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    le_inv_mul_iff₀ hR, ← dist_eq_norm]
  exact hz.le

variable [Zoom] {P R : Hy ℝ} {x y : Hy P4}

lemma cut_jet (h : SmallRadius R) (hx : Ev (dist x y ≤ R)) :
    AllJetAt poly 1 (cut y R) x := by
  have e : Ev (0 ≤ ‖-y + x‖ ∧ ‖-y + x‖ ≤ R) := filter_all _i => by
    rw [add_comm, ← sub_eq_add_neg]
    exact ⟨norm_nonneg _, by simpa only [dist_eq_norm] using (¡hx)⟩
  have hi : AllJetAt poly 1 (fun z => z - y) x := by
    have hj := AllJetAt.id (show ‖-y + x‖ ≲[poly] 1 by ugrow [e, h.poly_size])
    simpa only [sub_eq_add_neg, add_comm] using hj.comp_add_left (x := x) (-y)
  have hi' := hi.const_smul (show R⁻¹ ≲[poly] 1 by ugrow [h.poly_size])
  simp only [one_mul] at hi'
  refine hi'.comp_left (g := ⇑cap) (.of_compact (isCompact_closedBall 0 1)
    (fun _ _ => cap.contDiff.contDiffAt) ?_)
  filter_upwards [h.pos, hx] with i hp hx
  rwa [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one, ← dist_eq_norm]

lemma boxed (h : SmallRadius R) (hp : P ≐[subp] 1) (y : Hy P4) :
    Boxed P (Metric.ball y R) where
  size := hp
  box := by
    refine ⟨y, ?_⟩
    intro x hx
    simp only [Metric.mem_ball, dist_eq_norm] at hx
    constructor
    · have : Ev (R ≤ 1 / 4) := by ugrow [h.small]
      exact filter_all _i => by
        rw [← sp_sub]
        exact (norm_sp_le _).trans ((¡hx).le.trans (¡this))
    · have : Ev (|x 0 - y 0| ≤ R) :=
        filter_all _i => (norm_le_pi_norm (x - y) 0).trans (¡hx).le
      ugrow [this, h.small]

variable {E : Type} [NormedAddCommGroup E] {f : Hy (P4 → E)}

lemma singleton (h : SmallRadius R) (hp : P ≐[subp] 1)
    (hf : Ev (Over (Metric.ball y R) f)) :
    Ev (∀ z, dist z y ≤ R → wrap P f z = f z) := by
  have he : Ev (R + R < 1 ∧ R + R < |P|) := by ugrow [h.small, hp]
  filter_upwards [he, hf] with i e hf z hz
  apply wrap_single
  intro k hk
  refine (hf _ ?_).eq_of_nhds
  intro hm
  have hd : ‖vec P k‖ ≤ R + R := by
    simpa [dist_eq_norm] using dist_triangle (vec P k + z) y z |>.trans
      (add_le_add (Metric.mem_ball.mp hm).le ((dist_comm y z).trans_le hz))
  apply hk
  apply Prod.ext
  · by_contra hn
    have ha : |k.1 * P| < |P| :=
      ((norm_le_pi_norm (vec P k) 0).trans hd).trans_lt e.2
    rw [abs_mul] at ha
    exact ha.not_ge (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hn))
  · by_contra hn
    have ha := ((norm_sp_le _).trans hd).trans_lt e.1
    rw [vec, sp_tx] at ha
    exact ha.not_ge (one_le_norm_grid hn)

lemma vanish (h : SmallRadius R) (hp : P ≐[subp] 1)
    (hf : Ev (Over (Metric.ball y R) f)) :
    Ev (∀ z, ¬ Near P y R z → wrap P f =ᶠ[𝓝 z] 0) := by
  filter_upwards [(h.boxed hp y).can, hf] with _ hc hf z hz
  refine hc.quiet hf fun i hi => hz ⟨i.1, i.2, ?_⟩
  rw [add_comm]; exact hi

variable [Early] [NormedSpace ℝ E]

/-- Extend and periodize a field localized to one ball. -/
public theorem extend (hR : SmallRadius R) (hp : P ≐[subp] 1)
    (h : ∀ ⦃x : Hy P4⦄, Ev (dist x y ≤ R) → AllJetAt poly 1 f x)
    (hsmall : ∀ ⦃x : Hy P4⦄, Ev (dist x y ∈ Ioc (R / 4) R) → NullJet f x) :
    ∃ u : Hy (Ground E),
      Fast P u ∧
      Ev (∀ x, dist x y ≤ R / 2 → u.uncurry x = f x) ∧
      Ev (∀ x, ¬ Near P y R x → u.uncurry =ᶠ[𝓝 x] 0) ∧
      ∀ ⦃x : Hy P4⦄, Ev (¬ Near P y (R / 3) x) → NullJet u.uncurry x := by
  let A : Hy (P4 → E) := fun x => cut y R x • f x
  have ho : Ev (Over (Metric.ball y R) A) :=
    filter_all _i => (cut_over (¡hR.pos) y).push (fun x a => a • f x) (fun _ => zero_smul ..)
  have hz (x : Hy P4) (hx : ¬ Ev (dist x y ≤ R)) : Ev (A =ᶠ[𝓝 x] 0) := by
    filter_upwards [ho, ev_not.mpr hx] with i ho hx
    exact ho _ fun he => hx (Metric.mem_ball.mp he).le
  have hb := hR.boxed hp y
  refine ⟨Ground.curry (wrap P A), hb.cycle ho subp_poly ?_, ?_⟩
  · intro x
    by_cases hx : Ev (dist x y ≤ R)
    · exact ((hR.cut_jet hx).smul (h hx)).mono (by ugrow [])
    · exact AllJetAt.zero.congr (hz _ hx)
  simp only [Ground.uncurry_curry]
  refine ⟨?_, hR.vanish hp ho, ?_⟩
  · filter_upwards [hR.singleton hp ho, hR.pos] with i e p x hx
    rw [e _ (by linarith)]
    simp [A, cut_one p hx]
  intro x hx
  suffices ∀ i : Hy WrapIndex, NullJet A (vec P i + x) from
    fun n k => hb.jet ho le_rfl fun i => this i n k
  intro i
  by_cases hi : Ev (dist (vec P i + x) y ≤ R)
  · refine NullJet.bilinearPoly (.flip (.lsmul ℝ ℝ)) (hsmall ?_) (hR.cut_jet hi)
    filter_upwards [hx, hi, hR.pos] with _ hx hi p
    refine ⟨?_, hi⟩
    by_contra! en
    apply hx
    refine ⟨i.1, i.2, ?_⟩
    rw [add_comm]
    exact en.trans_lt (by linarith)
  · exact .of_zero (hz _ hi)

end SmallRadius

end

/-! ## Nonstationary phase -/
open SmallRadius

section
variable [Zoom] [Early]
    {R M : Hy ℝ} {y : Hy P4} {φ a : Hy (P4 → ℂ)}
    (hs : SmallRadius R) (hM : M ≲[poly] 1)
    (hφ : ∀ ⦃x : Hy P4⦄, Ev (dist x y ≤ R) → AllJetAt subp 1 φ x)
    (ha : ∀ ⦃x : Hy P4⦄, Ev (dist x y ≤ R) → AllJetAt subp M a x)
    (hn : ‖fderiv ℝ φ y‖ ≐[subp] 1)
    (hp : Ev (∀ x, dist x y ≤ R → 0 ≤ (φ x).im))
    (hb : ∀ ⦃x : Hy P4⦄, Ev (dist x y ∈ Icc (R / 2) R) → r ≺[subp] (φ x).im)

include hs hφ ha hn hp hb in
lemma pulsed : Pulsed 1 (Metric.ball y R) φ M (fun x => cut y R x • a x) where
  box := hs.boxed (by ugrow []) y
  over := filter_all _i =>
    (cut_over (¡hs.pos) y).push (fun x t => t • a x) (fun _ => zero_smul ..)
  slow hx := hφ (hx.mono (fun hz => (Metric.mem_ball.mp hz).le))
  nonstat {x} hx := by
    have hd : Ev (0 ≤ dist x y ∧ dist x y ≤ R) :=
      hx.mono fun h => ⟨dist_nonneg, le_of_lt h⟩
    refine nonstat_segment (fun z hz => hφ ?_) hn.2 (by ugrow [hd, hs.small])
    exact filter_all _i => (convex_closedBall y R).segment_subset (¡hd).2
      (Metric.mem_closedBall_self (¡hs.pos).le) (¡hz)
  amp {x} hx := by
    have hd := hx.mono (fun hz => (Metric.mem_ball.mp hz).le)
    have hm : Ev (0 ≤ (φ x).im) := filter_all _i => (¡hp) _ (¡hd)
    by_cases hc : Ev (dist x y < R / 2)
    · apply amp_slow hm
      refine (ha hd).congr ?_
      filter_upwards [hs.pos, hc] with i p hc
      filter_upwards [(continuousAt_id.dist continuousAt_const).eventually
        (gt_mem_nhds hc)] with z hz
      exact (congrArg (· • a z) (cut_one p hz.le)).trans (one_smul ℝ _)
    · have hh := hb ((ev_not.mpr hc).mono not_lt.mp |>.and hd)
      exact amp_fast hm hh (((hs.cut_jet hd).smul ((ha hd).mono_budget subp_poly)).mono
        (by ugrow []))

include hs hM in
lemma integral_wave_ball {A : Hy (P4 → ℂ)} (h : Pulsed 1 (Metric.ball y R) φ M A) :
    ‖∫ x in Metric.closedBall y R, wave r φ A x‖ ≺[poly] 1 := by
  have he := hs.singleton h.box.size h.span
  have hz := hs.vanish h.box.size h.span
  have hc := concentrate (y := y) h.box.size (.of_forall one_pos) hs.small
    (h.cycle.mono hM) (fun x hx => by
      simp only [Ground.uncurry_curry]
      have : Ev (‖wrap 1 (wave r φ A) x‖ = 0) := filter_all _i => by
        rw [((¡hz) x (¡hx)).eq_of_nhds]; exact norm_zero
      ugrow [this])
  simp only [Ground.uncurry_curry] at hc
  have hd : Ev (0 ≤ ‖∫ x in Metric.closedBall y R, wave r φ A x‖ ∧
      ‖∫ x in Metric.closedBall y R, wave r φ A x‖ ≤
      ‖∫ x in brick 0 1, wrap 1 (wave r φ A) x‖ +
      ‖(∫ x in brick 0 1, wrap 1 (wave r φ A) x) -
        ∫ x in Metric.closedBall y R, wrap 1 (wave r φ A) x‖) := by
    filter_upwards [he] with i he
    refine ⟨norm_nonneg _, ?_⟩
    rw [setIntegral_congr_fun measurableSet_closedBall he]
    exact le_trans (by rw [sub_sub_cancel]) (norm_sub_le ..)
  ugrow [hd, hc, h.integral_tiny hM]

include hs hM hφ ha hn hp hb in
/-- Nonstationary phase. -/
public lemma oscillate :
    ‖∫ x in Metric.closedBall y R, Complex.exp (Complex.I * φ x / r) * a x‖ ≺[poly] 1 := by
  change ‖∫ x in Metric.closedBall y R, wave r φ a x‖ ≺[poly] 1
  let A : Hy (P4 → ℂ) := fun x => cut y R x • a x
  let D : Hy (P4 → ℂ) := wave r φ a - wave r φ A
  have ha' (x : Hy P4) (hx : Ev (dist x y ≤ R)) : AllJetAt poly 1 a x :=
    ((ha hx).mono_budget subp_poly).mono hM
  have hd : ‖∫ x in Metric.closedBall y R, D x‖ ≺[poly] 1 := by
    have hv : Ev (volume.real (Metric.closedBall y R) = (2 * R) ^ 4) :=
      filter_all _i => by
        rw [measureReal_def, Real.volume_pi_closedBall y (¡hs.pos).le, Fintype.card_fin,
          ENNReal.toReal_ofReal _]
        positivity
    refine negligible_setIntegral (.of_forall measure_closedBall_lt_top) (fun x hx => ?_)
    simp only [Metric.mem_closedBall] at hx
    suffices h : ‖D x‖ ≺[poly] 1 by ugrow [h, hv, hs.poly_size]
    by_cases hi : Ev (dist x y ≤ R / 2)
    · have : Ev (‖D x‖ = 0) := filter_all _i => by
        simp [D, wave, A, cut_one (¡hs.pos) (¡hi)]
      ugrow [this]
    · have hm : Ev (0 ≤ (φ x).im) := filter_all _i => (¡hp) _ (¡hx)
      have hh := hb (filter_all _i => ⟨(not_le.mp (¡(ev_not.mpr hi))).le, ¡hx⟩)
      have ha'' : AllJetAt poly 1 A x :=
        ((hs.cut_jet hx).smul (ha' x hx)).mono (by ugrow [])
      exact ((wave_tiny (hφ hx) (ha' x hx) hm hh).sub (wave_tiny (hφ hx) ha'' hm hh)).tiny_val
  have h : Pulsed 1 (Metric.ball y R) φ M A := pulsed hs hφ ha hn hp hb
  have hc : Ev (ContinuousOn (wave r φ a) (Metric.closedBall y R)) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ((wave_poly (hφ hx) (ha' x hx)) 0).cd.mono fun hi => hi.continuousAt.continuousWithinAt
  have he : Ev (0 ≤ ‖∫ x in Metric.closedBall y R, wave r φ a x‖ ∧
      ‖∫ x in Metric.closedBall y R, wave r φ a x‖ ≤
      ‖∫ x in Metric.closedBall y R, D x‖ + ‖∫ x in Metric.closedBall y R, wave r φ A x‖) := by
    filter_upwards [hc, h.cd] with _ hc hc'
    refine ⟨norm_nonneg _, le_trans ?_ (norm_add_le ..)⟩
    simp only [D, Pi.sub_apply]
    rw [integral_sub (hc.integrableOn_compact (isCompact_closedBall ..))
      (hc'.continuous.continuousOn.integrableOn_compact (isCompact_closedBall ..)),
      sub_add_cancel]
  ugrow [he, hd, integral_wave_ball hs hM h]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep

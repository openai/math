module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Hear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Uniform
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeStation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Crossing a red thread

Use the shard theorem on short passages through the thread. We orient
the crossing, match a phase launch on the incident covector ray, and
obtain a wavelet with negligible missing (terminal) endpoint in the
heart. This is not an invocation of propagation of singularities for
the whole ray: coefficients are rough on the thread.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Cross
open _root_.Set _root_.Filter Topology SmoothBranching.Ultra _root_.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame SmoothBranching.Bichar SmoothBranching.Geometry
open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Orientation -/

lemma pair_pos {H} (h : Sliced H) {p q : V 3} (hp : p ≠ 0) (hq : q ≠ 0)
    (skew : ∀ c : ℝ, 0 < c → p ≠ c • q) : 0 < wav H p ⬝ᵥ tang H q := by
  have w := wav_spec h hp
  have v := wav_spec h hq
  have n := h.bil_inv_nonpos w.null.le w.neg.le v.null.le v.neg.le
  rw [bil, raise_wav h hq, dotProduct_smul] at n
  refine lt_of_le_of_ne (le_of_not_gt fun g => (mul_pos_of_neg_of_neg (aff_neg h hq) g).not_ge n) ?_
  intro zero
  obtain ⟨c, pos, eq⟩ := align_cov h hp hq zero.symm
  exact skew c pos eq

section

variable {a : ℕ} {s : ℝ → Slot a} {u : Slot a} {t : ℝ}

lemma unchart_side (ok : (s t).OK) (ds : HasDerivAt s u t) (d : V 3) :
    ((jacmat (unchart s) ((s t).pt t)) *ᵥ (tx 0 d)) 1 = (s t).ray.2 ⬝ᵥ d := by
  let v := ((s t).Xjet u 0)⁻¹ *ᵥ tx 0 d
  have h : (s t).Xjet u 0 *ᵥ v = tx 0 d := by
    rw [show v = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (ok.unit_Xjet ..),
      Matrix.one_mulVec]
  rw [Slot.Xjet_mulVec] at h
  have e : v 0 = 0 := congrFun h 0
  rw [e, zero_smul, zero_add] at h
  rw [Slot.pt, ← chart_tx, jac_unchart (z := tx t 0) ds ok]
  change v 1 = _
  have k := ok.normal_dot 0 (sp v)
  have m : (s t).DX 0 *ᵥ sp v = d := congrArg sp h
  rw [m] at k
  exact k.symm

lemma side_cov (ok : ∀ r, (s r).OK) (ds : HasDerivAt s u t)
    {H : Mat 4 4} (h : Sliced H)
    (pt : HasDerivAt (fun t => (s t).pt t) (tang H (s t).ray.2) t)
    (p : V 3) :
    ((jacmat (unchart s) ((s t).pt t)) *ᵥ tang H p) 1 =
      wav H (s t).ray.2 ⬝ᵥ tang H p := by
  have f := (diff_unchart (z := (s t).pt t) ds.differentiableAt (ok t)).hasFDerivAt
  have eq : (jacmat (unchart s) ((s t).pt t)) *ᵥ tang H (s t).ray.2 = tx 1 0 := by
    rw [jacmat_mulVec]
    have a := HasFDerivAt.comp_hasDerivAt t (by exact f) pt
    apply a.unique
    refine ((hasDerivAt_id' t).tx (hasDerivAt_const _ 0)).congr_of_eventuallyEq
      (.of_forall fun r => ?_)
    rw [Function.comp_apply, Slot.pt, ← chart_tx, unchart_chart (ok _)]
  rw [show tang H p = tx 0 (sp (tang H p - tang H (s t).ray.2)) + tang H (s t).ray.2 by
        apply sub_eq_iff_eq_add.mp
        simpa using (tx_sp (tang H p - tang H (s t).ray.2)).symm, Matrix.mulVec_add, eq, dotProduct_add, dot_tx,
      wav_tang h (show (s t).ray.2 ≠ 0 from (ok t).normal_ne 0), Pi.add_apply, unchart_side (ok t) ds, sp_wav, mul_zero, zero_add]
  rfl

end

variable {e : Cal.Env} {n : ℕ} (b : Scope e n)
abbrev tip := fun t => (b.τ.frame t).pt t
abbrev keel := fun t => (b.τ.frame t).ray.2

variable {b} {x : V 4} {z : Sky} {t : ℝ}

namespace Hut

variable [Cal.SiteCore] (p : b.Hut)
include p

lemma tip_red (t) : b.tip t = tx t (b.shell.red t).1 := by rw [p.red]; rfl

lemma hit_tip (h : x ∉ b.punctured) : x = b.tip (x 0) := by
  rw [p.tip_red]
  rw [← show sp x = _ from not_not.mp h, tx_sp]

lemma aligned_tip : Aligned b.P b.g b.τ.rates b.τ.frame := p.matched.aligned

lemma frame_ok (t) : (b.τ.frame t).OK := (p.aligned_tip.good t).ok

lemma keel_ne (t) : b.keel t ≠ 0 := (p.frame_ok t).normal_ne 0

variable [ReadingAPI]

lemma tip_deriv (t) : HasDerivAt b.tip (tang (b.g (b.tip t)) (b.keel t)) t := by
  have f := p.aligned_tip.facts
  unfold keel
  rw [f.ray_eq, rescale_snd, tang_smul _ _ (mul_pos (rad_pos_iff.mpr (p.keel_ne 0)) (Real.exp_pos _)),
      show b.tip = _ from funext f.pt]
  exact (f.red.facts.lives t).base_deriv

lemma keel_defect (t) : b.sheet.defect t (normed (b.τ.frame t).ray) = 0 := by
  have f := p.aligned_tip.facts
  have e : seam b.τ.frame = _ := p.matched.red
  rw [f.pRay_eq, p.sheet.defect_pRay (f.red.facts.lives t) (f.red.facts.lives 0), ← f.pRay_eq]
  exact (congrArg (b.sheet.defect 0) e).trans (p.sheet.defect_phase 0 _)

lemma front_crossing (c : b.Crossing z t) (hit : b.vertex z t = b.tip t) :
    0 < -1 * ((jacmat (unchart b.τ.frame) (b.tip t)) *ᵥ
      (b.quad (b.tip t) *ᵥ b.momentum z t)) 1 ∧
    0 < b.momentum z t ⬝ᵥ deriv b.tip t := by
  let y := z.atTime b.g t
  change y.1 = _ at hit
  have skew (a : ℝ) (pos : 0 < a) : y.2 ≠ a • b.keel t := by
    intro e
    have r : Bichar.ray b.g z.t z.phase t = rescale a (b.τ.frame t).ray :=
      Prod.ext (congrArg sp hit) e
    apply c.transverse
    rw [pRay, r, normed_rescale pos]
    exact p.keel_defect t
  have ny : y.2 ≠ 0 := c.lives.finish.2
  have room' : y.1 ∈ room := p.radius c.gap.le
  have sl := (p.regular room').sliced
  have dt := p.tip_deriv t
  rw [← hit] at dt
  constructor
  · rw [← hit, momentum, Sky.cov, p.quad_eq room', Matrix.smul_mulVec, raise_wav sl ny,
      smul_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, neg_one_mul]
    apply mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (p.weight_pos room') (aff_neg sl ny)))
    rw [congrArg (jacmat (unchart b.τ.frame)) hit,
      side_cov p.frame_ok (p.aligned_tip.facts.cd.differentiable (by decide) t).hasDerivAt sl dt]
    refine pair_pos sl (p.keel_ne t) ny fun a pos eq => skew _ (inv_pos.mpr pos) ?_
    exact ((congrArg (a⁻¹ • ·) eq).trans (inv_smul_smul₀ pos.ne' _)).symm
  · rw [dt.deriv]
    exact pair_pos sl ny (p.keel_ne t) skew

end Hut

/-! ## Red base -/

open Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg

abbrev sector (b : Scope e n) (M : Mold) := M.core b.τ.view 2
abbrev flatten (b : Scope e n) := unchart b.τ.frame
abbrev codes (b : Scope e n) := fun x => (b.lc x).toComplex

variable {M : Mold}

lemma tip_chart (b : Scope e n) (t) : b.tip t = chart b.τ.frame (tx t 0) :=
  (chart_tx ..).symm

section
open scoped SmoothBranching.Ultra.UPar
variable [Cal.SiteCore]

lemma Hut.flush (p : b.Hut) (t) : b.flatten (b.tip t) = tx t 0 := by
  rw [tip_chart]
  exact unchart_chart (p.frame_ok t)

lemma Hut.inner [ReadingAPI] (p : b.Hut) (m : M.Built b.s.ref) (t) :
    ∀ᶠ x in 𝓝 (b.tip t), x ∈ b.heart → Profile.inside (b.sector M) 4 (b.flatten x) := by
  let S := b.sector M
  have v : S.Valid := m.core_valid
  have c : Tendsto (fun x => sp (b.flatten x)) (𝓝 (b.tip t)) (𝓝 0) := by
    have d := (cd_unchart (z := b.tip t) p.aligned_tip.facts.cd.contDiffAt (p.frame_ok _)).continuousAt
    have k := d.sp
    simpa [p.flush] using k.tendsto
  have h₀ : S.ρ 0 < S.R := by simpa [Sector.ρ] using v.R_pos
  filter_upwards [c.eventually (v.continuous_ρ.continuousAt.eventually (Iio_mem_nhds h₀)),
    c.eventually ((continuous_apply 0).continuousAt.eventually (Ioi_mem_nhds v.bot_neg)),
    c.eventually (continuous_norm.continuousAt.eventually (Iic_mem_nhds (by simpa using m.rad_pos)))]
  intro x r bot rad hx
  let d := S.ρ (sp (b.flatten x))
  have n : 0 ≤ d := v.ρ_nonneg _
  have hi : (b.flatten x) 1 < d * (S.hi - 4 - d ^ S.δ) := by
    rw [show S.hi - 4 = M.hi + -2 by change M.hi + 2 - 4 = _; ring]
    exact ((M.mem_D ..).mp (m.covers _ hx.1 (p.away hx.2))).2 rad
  refine ⟨⟨trivial, r, bot, hi.trans_le (mul_le_mul_of_nonneg_left ?_ n)⟩,
          hi.le.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg n _)) n)⟩
  exact sub_le_sub_right (sub_le_self _ (by norm_num)) _

variable [Cusp.Engine] [Tracks]

omit [Cal.SiteCore] [Cusp.Engine] [Tracks] in
lemma strand [Wedge.ZoomAPI] {ι : Type} [Fintype ι] [DecidableEq ι] {l : V 4 → WJ.LC ι ℝ}
    {S : Sector} {δ : ℝ} (h : Zoom .base S 1 δ l) (t) :
    Profile.Aligned S t (fun x => (l x).a) := by
  intro z _ band i j
  apply ((ZoomAPI.rules h).principal i j z band).mono
  refine .of_ev_eq ((h.valid.rho_pos band).mono fun d => ?_)
  change 1 * S.ρ (sp z) ^ (S.r.weight4 i + S.r.weight4 j - 1) = _
  rw [one_mul, Real.rpow_sub d, Real.rpow_add d, Real.rpow_one,
    Rates.scale4_apply, Rates.scale4_apply]

omit [Cal.SiteCore] [Cusp.Engine] [Tracks] in
lemma coefficients [Reduced.ReducedAPI] (x) :
    b.codes x = Profile.coeff Reduced.qform b.weather.uncurry b.τ.u.uncurry x := by
  rw [Profile.coeff, Reduced.qform_one, ← Ground.uncurry_j2]
  rfl

variable [ReadingAPI] [Gear.Climate] [Wedge.ZoomAPI] [RegularityAPI] [StationAPI]
    [Reduced.ReducedAPI]

lemma Pod.red_base (p : b.Pod) (v : Vocal b.s b.τ M) (t) :
    Profile.Base Reduced.qform b.weather.uncurry b.τ.u.uncurry (b.tip t) b.τ.frame
      (b.sector M) t b.τ.rates.m b.quad b.heart b.codes where
  sector := v.built.core_valid
  time := trivial
  center := b.tip_chart t
  slot := p.hut.frame_ok
  smooth := by
    have h := (RegularityAPI.sounds v).smooth_slots
    exact h.fst
  params := .of_forall fun _ => p.weather_ok.cd.contDiffAt
  field_cd := by
    have hi : 2 ≤ e.θ.xt / 10 := by unfold Turf.xt; upar at p.valid.tower
    exact p.basic.smooth.of_le hi _ trivial _
  field := (RegularityAPI.sounds v).whole
  law := by
    have k := p.hut.ki (x := b.tip t) (by rw [p.hut.tip_red]; exact (p.hut.gap_red t).le)
    filter_upwards [continuous_snd.continuousAt.eventually
      (Reduced.isOpen_good.eventually_mem (p.good k))] with w g
    rw [Reduced.qform_one]
    exact ⟨Reduced.form_smoothAt g, (Reduced.form_good g).1.isSymm⟩
  primary := .of_forall fun _ => rfl
  aligned := strand (StationAPI.windows v (w := 2) (.of_forall (by norm_num))).active.zoom t
  target := ⟨4, by norm_num, p.hut.inner v.built t⟩
  actual := .of_forall coefficients

/-- Wave comparison depth; more than the red receipt needs, much less
than the metric regularity budget. -/
def brass (θ : Turf) := Cusp.buffer θ + 1000

abbrev Eye (b : Scope e n) (M : Mold) :=
  ∀ t, UniformRedCriterion univ b.quad (brass e.θ) b.heart b.codes (b.tip t)
    b.flatten b.flatten (b.sector M) true

lemma Pod.eye [UniformAPI] (p : b.Pod) (v : Vocal b.s b.τ M) : b.Eye M := by
  intro t
  apply UniformAPI.base (p.red_base v t)
  have m : Cusp.Bright e.θ b.τ.rates := p.basic.reg.bright
  have n := (abs_lt.mp m.near).1
  unfold Turf.Splan at n
  have hi : (brass e.θ : ℝ) + 6 ≤ e.θ.S := by
    unfold brass Cusp.buffer Cusp.N
    upar at p.valid.tower
  unfold Rates.m Rates.mean
  linarith [m.valid.α_small 0, m.valid.α_small 1]

end

/-! ## Passage -/

structure Reed (b : Scope e n) (U : Set (V 4)) (P : Passage) : Prop where
  good : P.Good
  open_at : U ∈ 𝓝 (P.x 0)
  eject (x : Hy (V 4)) : ‖x - P.x P.H‖ ≺ 1 → Ev (x ∉ b.heart)
  halo {s : Hy ℝ} {x : Hy (V 4)} : P.Halo (tx s x) →
    ∃ y q, Near (𝓝 y) x ∧ Near (𝓝 q) (P.p s) ∧ U ∈ 𝓝 y ∧
      0 < q ⬝ᵥ deriv b.tip (y 0)

abbrev CInk := V 4 → Ten ℂ
abbrev Spray := Hy (Wavelet SymIx)
abbrev hue (q : V 4) := fun x => q ⬝ᵥ x

structure Gem (b : Scope e n) (M : Mold) (P : Passage) (σ : Scale)
    (q : Hy (V 4)) (a : Hy CInk) (w : Spray) : Prop where
  wave : Shard σ P false {brass e.θ} b.heart b.codes σ.K⁻¹ (hue q) a w
  tip {s t : Hy ℝ} : P.Here (tx s (b.tip t)) → Clean σ w (tx s (b.tip t))
  quiet : ∃ y, QuietExtras σ P (brass e.θ) b.flatten (b.sector M) y w

def Seeds (b : Scope e n) (M : Mold) (P : Passage) : Prop :=
  ∀ (σ : Scale), Mid σ σ.K⁻¹ → ∀ (q : Hy (V 4)), ‖q - P.p 0‖ ≺ 1 →
    ∀ a, Kick σ.sub (P.x 0) a → ∃ w, b.Gem M P σ q a w

variable [Cal.SiteCore] [ReadingAPI]

lemma Hut.height (p : b.Hut) : Continuous (deriv b.tip) :=
  (contDiff_iff_contDiffAt.mpr fun _ =>
    Slot.cd_pt p.aligned_tip.facts.cd.contDiffAt contDiffAt_id).continuous_deriv (by decide)

/-- Feed a passage arbitrarily close to a red crossing. The hit is
located on the trajectory (we only need its pre-crossing piece);
the start does not depend on frequency. -/
lemma Eye.strike (eye : b.Eye M) (p : b.Hut)
    (c : b.Crossing z t) (hit : b.vertex z t = b.tip t) (lt : z.t < t)
    {U : Set (V 4)} (hU : U ∈ 𝓝 (b.tip t)) :
    ∃ P : Passage, b.Reed U P ∧ b.Seeds M P ∧
      ∃ r ∈ Ico z.t t, P.x 0 = b.vertex z r ∧ P.p 0 = b.momentum z r := by
  have th : z.ThroughTo b.g room t := ⟨c.lives, fun _ h => p.radius (c.before h)⟩
  obtain ⟨sign, sensed⟩ := p.front_crossing c hit
  obtain ⟨δ, pos, small⟩ : ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall (b.tip t, b.momentum z t) δ ⊆
        {a | U ∈ 𝓝 a.1 ∧ a.1 ∈ room ∧ 0 < a.2 ⬝ᵥ deriv b.tip (a.1 0)} := by
    apply Metric.nhds_basis_closedBall.mem_iff.mp
    have f := (continuous_fst.tendsto (b.tip t, b.momentum z t))
    apply eventually_mem_set.mp
    simp only [mem_ofPred]
    refine (f.eventually (eventually_eventually_nhds.mpr hU)).and
      ((f.eventually (room_open.eventually_mem (hit ▸ th.finish))).and ?_)
    exact (continuous_snd.dotProduct (p.height.comp
      ((continuous_apply 0).comp continuous_fst))).continuousAt.eventually (Ioi_mem_nhds sensed)
  obtain ⟨h, match', P, g, tr, _, len, xh, ph, close, _, off, feed⟩ :=
    ((p.intercepts lt th).and (eye t _ _ (.inr rfl) sign δ pos)).exists
  have in_ball {s} (hs : s ∈ Icc 0 P.H) :
      (P.x s, P.p s) ∈ Metric.closedBall (b.tip t, b.momentum z t) δ :=
    max_le (close _ hs).1.le (close _ hs).2.le
  have room' s (hs : s ∈ Icc 0 h) : P.x s ∈ room :=
    (small (in_ball ⟨hs.1, by linarith [hs.1, hs.2]⟩)).2.1
  refine ⟨_, ⟨g, (small (in_ball (left_mem_Icc.mpr g.pos.le))).1, off, ?_⟩, ?_,
    match' _ _ tr room' (xh.trans hit.symm) ph⟩
  · intro s x halo
    obtain ⟨a, mem, d⟩ := (isCompact_closedBall ..).exists_near (halo.1.mono fun f => in_ball f)
    refine ⟨_, _, d.fst.trans_dist ?_, d.snd, (small mem).1, (small mem).2.2⟩
    simp only [dist_eq_norm', near_zero_iff]
    exact halo.2
  · intro σ mid q near a kick
    obtain ⟨w, wave, clean, quiet⟩ := feed σ trivial _ _ _ mid near kick
    exact ⟨w, wave, fun h => clean _ h (.of_forall (by simp [p.flush])), _, quiet rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

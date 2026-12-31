module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Start
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.IdealAPI

/-!
# Convergence and horizon readout (VI §JC2)

This completes the main ideal ingress argument.

* `Canvas.web`: fixed horizon, full length up to Scri.
* `score`: regular formula in collar coordinates giving screen.
* `Stage`: compute the screen and address inputs.
* `Caravan.make`: stages with common Turn and margin.
* `Caravan.ready`: convergence properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.ADS Canvas SmoothBranching.Coord

/-!
## Limit horizon

On the canvas there is already a fixed full horizon; mark its
final edge, where it meets Scri, by the calibration sphere. In
the horizontal coordinates, the same web formalism applies as
for a slab horizon (here using the unphysical metric).
-/

namespace Canvas
variable (a : Canvas) {q : V 4} {x : V 3}
open _root_.Star SmoothBranching.ADS.Star

def ch := {q ∈ a.u.K | a.h q = 0}

def web : Web where
  G := a.sky
  h := a.horizon
  K := a.out '' a.ch
  f := -(a.u.Ω ∘ a.out.symm)
  top := a.out ∘ a.Q ∘ a.endpt

def web_inv := sp ∘ a.decode ∘ a.out.symm

lemma web_top (x) : a.web.top x = a.out (a.Q (a.endpt x)) := rfl

lemma ch_compact : IsCompact a.ch := by
  have e : a.ch = {q ∈ a.boxed | a.h q = 0} :=
    Set.ext fun _ => ⟨fun h => ⟨a.boxed_zero h.1 h.2, h.2⟩,
      fun h => ⟨Or.inl h.1, h.2⟩⟩
  rw [e]
  refine compact_of_local a.boxed_compact _ (fun q hq hn => ?_)
  have h := a.label (Or.inl hq)
  exact (h.2.1 (h.1.lt_of_ne hn)).mono fun _ h => h.ne

lemma web_mem : a.out q ∈ a.web.K ↔ q ∈ a.ch := a.out.injective.mem_set_image
lemma web_h (q) : a.web.h (a.out q) = a.h q := a.horizon_out _
lemma web_f (q) : a.web.f (a.out q) = -a.u.Ω q := by
  change -a.u.Ω _ = _
  rw [Homeomorph.symm_apply_apply]

variable [Static.API] [Quiet.EdgeAPI]

lemma web_cd (hq : q ∈ a.u.K) : ContDiffAt ℝ 1 a.web.f (a.out q) :=
  (ContDiffAt.comp _ (by rw [a.out.symm_apply_apply]; exact (a.reg hq).cd.of_le a.nj)
    (a.back_n _).cd).neg.of_le a.n_one

lemma web_regular : a.web.Regular where
  compact := a.ch_compact.image a.out.continuous
  local_iff := by
    rintro _ ⟨q, h, rfl⟩
    apply (a.out_n _).transfer
    filter_upwards [a.local_iff h.1] with p hp
    rw [web_mem, ch, mem_ofPred, hp, clock_nonneg, web_h, web_f, neg_nonpos]
    exact ⟨fun ⟨⟨x, y, _⟩, z⟩ => ⟨x, z, y⟩, fun ⟨x, z, y⟩ => ⟨⟨x, y, z.le⟩, z⟩⟩
  solution := by
    rintro _ ⟨q, h, rfl⟩
    exact a.solution h.1 h.2
  face := by
    rintro _ ⟨q, h, rfl⟩ e
    rw [web_f, neg_eq_zero] at e
    exact ⟨a.web_cd h.1, a.cross h.1 h.2 e⟩
  inside := by
    rintro _ ⟨q, h, rfl⟩ e
    exact (a.web_cd h.1).continuousAt.eventually (gt_mem_nhds e)

lemma web_bot : tx 0 x ∈ a.web.K ↔ a.sec x = rad x := by
  rw [← a.out_base, a.web_mem, ch, mem_ofPred]
  exact ⟨fun h => (a.base_mark h.1).mp h.2,
    fun h => ⟨a.base_mem.mpr h.le, (a.base_mark (a.base_mem.mpr h.le)).mpr h⟩⟩

lemma web_base :
    (fun n => tx 0 (a.sec n • n)) '' {n | rad n = 1} = {p ∈ a.web.K | p 0 = 0} := by
  ext p
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨a.web_bot.mpr ?_, rfl⟩
    have u := (a.sec_range n).1
    exact (a.row.sample.sec_smul u n).trans (radius u hn).symm
  · rintro ⟨hp, h⟩
    have e : tx 0 (sp p) = p := by rw [← h, tx_sp]
    have r := a.web_bot.mp (e.symm ▸ hp)
    have h' : a.sec (SmoothBranching.angle (sp p)) = _ := (a.row.sample.sec_angle _).trans r
    exact ⟨SmoothBranching.angle (sp p), rad_angle _, by dsimp only; rw [h', rad_smul_angle, e]⟩

variable [Box.NewsAPI] [CurvatureAPI] [BianchiAPI]

omit [Quiet.EdgeAPI] in
lemma web_left (hx : rad x = 1) : a.web_inv (a.web.top x) = x := by
  have e := (a.decode_left (a.spine_end hx)).eq_of_nhds
  rw [Function.comp_apply, id_eq] at e
  simp only [web_inv, Function.comp_apply, web_top, Homeomorph.symm_apply_apply, e]
  exact sp_tx ..

lemma valid : a.web.Valid where
  toRegular := a.web_regular
  bot := ⟨a.sec, fun _ hn => ⟨(a.sec_range _).1, (a.clean.sec_cd (unit_ne hn)).of_le (by
    exact_mod_cast (show 1 ≤ a.l + 1 by omega))⟩, a.web_base⟩
  top_bij := by
    refine ⟨fun n hn => ?_, LeftInvOn.injOn (fun _ h => a.web_left h), ?_⟩
    · have h := a.spine_end hn
      have m := a.spine_mem h
      rw [web_top, mem_ofPred, web_mem, web_f, (a.span.seam m).Ω.eq_of_nhds, a.spine_zero h, neg_zero]
      exact ⟨⟨Or.inl m, a.hit_end hn⟩, rfl⟩
    · rintro _ ⟨⟨q, h, rfl⟩, e⟩
      have hb := a.boxed_zero h.1 h.2
      rw [web_f, neg_eq_zero, (a.span.seam hb).Ω.eq_of_nhds] at e
      obtain ⟨p, hp, rfl⟩ := a.spine_cover hb e
      exact ⟨sp p, hp.1, by rw [web_top, endpt, ← (a.spine_hit hp).mp h.2, tx_sp]⟩
  top_cd _ hn := ((a.out_n _).cd.comp _
      ((a.spine_runs (a.spine_end hn)).cd.comp (f := a.endpt) _
        ((a.D_cd (unit_ne hn)).tx contDiffAt_id))).of_le a.n_one
  top_inv _ hn := by
    refine ⟨a.web_inv, ?_, Eventually.of_forall (fun _ h => a.web_left h)⟩
    rw [web_top]
    refine ((ContDiffAt.comp _ ?_ (a.back_n _).cd).sp).of_le a.n_one
    rw [Homeomorph.symm_apply_apply]
    exact (a.decode_chart (a.spine_end hn)).cd

end Canvas

/-!
## Formula for the rescaled screen

Use the map `ringMap` that, with depth and y fixed, sends AP
angles to the collar parameter space. We build the regular
scaled angular metric (`score`) even at y = 0. Then, at
calibrated points on Scri, `score` is round by `Cal.angular`
(and invariance under Turn). This regularization is possible
thanks to the exact transport of M, cancelling y.
-/

section
variable {a : Canvas} {t : Turn} {x : V 3} {d y : ℝ}

/-- Lift of an AP direction. -/
def orient (t : Turn) (x) := t.act (dir x)

def ringMap (t) (y d) (x) := tx d (lift y (orient t x))

lemma orient_unit (hx : x ≠ 0) : rad (orient t x) = 1 :=
  (t.rad_act _).trans (rad_dir hx)

lemma orient_cd {k} (hx : x ≠ 0) : ContDiffAt ℝ k (orient t) x :=
  t.act.contDiff.contDiffAt.comp _ (contDiffAt_dir hx)

lemma ring_joint {k} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j l : E → ℝ} {u : E → V 3} {z : E} (hx : u z ≠ 0)
    (cj : ContDiffAt ℝ k j z) (cl : ContDiffAt ℝ k l z) (cu : ContDiffAt ℝ k u z) :
    ContDiffAt ℝ k (fun w => ringMap t (j w) (l w) (u w)) z :=
  cl.tx (((contDiffAt_const (c := (1 : ℝ))).add cj).smul ((orient_cd (t := t) hx).comp _ cu))

lemma ring_cd {k} (hx : x ≠ 0) : ContDiffAt ℝ k (ringMap t y d) x :=
  ring_joint (u := id) hx contDiffAt_const contDiffAt_const contDiffAt_id

lemma ring_total {k} {z : ℝ × ℝ × V 3} (hx : z.2.2 ≠ 0) :
    ContDiffAt ℝ k (fun w => ringMap t w.1 w.2.1 w.2.2) z :=
  ring_joint (u := fun z : ℝ × ℝ × V 3 => z.2.2) hx contDiffAt_id.fst
    contDiffAt_id.snd.fst contDiffAt_id.snd.snd

lemma ring_zero : ringMap t 0 d = tx d ∘ orient t := by
  ext1 x; rw [ringMap, lift_zero]; rfl

lemma d_zero (hx : x ≠ 0) (u) :
    fderiv ℝ (ringMap t 0 d) x u = tx 0 (t.act (fderiv ℝ dir x u)) := by
  rw [ring_zero, fderiv_comp (g := tx d) x ((differentiableAt_const d).tx differentiableAt_id)
      ((orient_cd hx).differentiableAt one_ne_zero),
    show orient t = t.act ∘ dir from rfl,
    fderiv_comp x t.act.differentiableAt (differentiableAt_dir hx), t.act.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← jacmat_mulVec, jacmat_tx_mulVec]

lemma ring_jac {k} {z : ℝ × ℝ × V 3} (hx : z.2.2 ≠ 0) :
    ContDiffAt ℝ k (fun w => jacmat (ringMap t w.1 w.2.1) w.2.2) z := by
  let f (w : ℝ × ℝ × V 3) := ringMap t w.1 w.2.1
  have c : ContDiffAt ℝ (k + 1) (Function.uncurry f) (z, z.2.2) :=
    ring_joint (u := Prod.snd) hx contDiffAt_id.fst.fst contDiffAt_id.fst.snd.fst contDiffAt_id.snd
  have d := c.fderiv (g := fun w : ℝ × ℝ × V 3 => w.2.2) contDiffAt_id.snd.snd le_rfl
  exact contDiffAt_matrix.mpr fun j i =>
    contDiffAt_pi.mp (d.clm_apply (contDiffAt_const (c := Pi.single i 1))) j

/-- Score. For positive y in the affine patch (and if scaled to the target
radius), this equals the screen metric. At zero y it equals the round metric. -/
def score (a : Canvas) (t : Turn) (z : ℝ × ℝ × V 3) : Mat 3 3 :=
  ((rimL a.R z.1 - z.1 * z.2.1)⁻¹ * a.M (ringMap t z.1 z.2.1 z.2.2)) ^ 2 •
    pullback (ringMap t z.1 z.2.1) (pullback a.Q a.c.g) z.2.2

lemma orth (hx : x ≠ 0) (u) : orient t x ⬝ᵥ t.act (fderiv ℝ dir x u) = 0 := by
  rw [orient, Turn.dot_act, fderiv_dir hx, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    ← rad_sq, rad_dir hx]
  simp

variable [Static.API]

lemma score_cd (hx : x ≠ 0) (h : a.Runs (ringMap t 0 d x)) :
    ContDiffAt ℝ a.k (score a t) (0, d, x) := by
  let z := ((0 : ℝ), d, x)
  let f (w : ℝ × ℝ × V 3) := ringMap t w.1 w.2.1 w.2.2
  have c : ContDiffAt ℝ a.k f z := ring_total hx
  have g : ContDiffAt ℝ a.k (pullback a.Q a.c.g) (ringMap t 0 d x) :=
    contDiffAt_pullback (h.field.cd_g.of_le a.kj) h.cd
  have j := ring_jac (t := t) (k := a.k) (z := z) hx
  have u := (((narrow_zero a.large).rimL_cd.of_le a.k_top).comp (f := Prod.fst) z
    contDiffAt_id.fst).sub (contDiffAt_id.fst.mul contDiffAt_id.snd.fst)
  have v := (h.cdM.of_le a.kn).comp (f := f) z c
  refine (((u.inv ?_).mul v).pow 2).smul
    ((j.matrix_transpose.matrix_mul (g.comp (f := f) z c)).matrix_mul j)
  simp [z, rimL_zero a.large]

variable [Box.NewsAPI] [CurvatureAPI] [BianchiAPI]

lemma score_zero (hx : x ≠ 0) (h : a.Cal d (orient t x)) :
    score a t (0, d, x) = Ideal.round (d, x) := by
  simp only [score, rimL_zero a.large, zero_mul, sub_zero, inv_one, one_mul, Ideal.round]
  apply bil_ext
  intro u v
  rw [smul_bil, Ideal.bil_pull, Ideal.bil_pull, d_zero hx, d_zero hx, ring_zero,
    Function.comp_apply, h.angular (orth hx u) (orth hx v), Turn.dot_act, Ideal.bil_pull, bil_one]

end

/-!
## Score computes the screens

By the static formula the screen is round at nonpositive depth.
Even in a uniform neighborhood of zero depth it's eventually
round, thanks to overlap of the two patches (`Stage.joint_screen`).
For the positive depth range we have `Stage.score_screen`.
-/

namespace Stage
open scoped SmoothBranching.RealArith
variable {a : Canvas} {r : NP.Rig} {m δ : ℝ} {s : Shot}
variable (b : Stage a r m δ s)
variable {p : V 4} {x : V 3} {d : ℝ}

lemma static_screen (hx : x ≠ 0) (hl : level m s.ε d < 2)
    (he : b.μ (b.frame d (dir x)) = model s.ε (b.frame d (dir x))) :
    screen m s.ε 0 b.μ (d, x) = Ideal.round (d, x) := by
  let f := b.frame d ∘ dir
  have hw : W (f x) < 2 := (W_ap _ hl (rad_dir hx)).trans_lt hl
  have e : N ∘ f =ᶠ[𝓝 x] dir :=
    (eventually_ne_nhds hx).mono fun _ h => N_ap _ hl (rad_dir h)
  have c : ContDiffAt ℝ 1 f x :=
    cd_apAt contDiffAt_const contDiffAt_const (contDiffAt_dir hx)
  have h := c.differentiableAt one_ne_zero
  have g := eval_chain (diff_N hw) h e
  have p := eval_time h (h := fun _ => 0) (Eventually.of_forall fun _ => rfl)
  change b.μ (f x) = model s.ε (f x) at he
  change pullback f b.μ x = pullback dir (fun _ => 1) x
  apply bil_ext
  intro u v
  rw [Ideal.bil_pull, he, model_schwarz, g, g, Ideal.bil_pull, bil_one, p, p]
  simp

lemma early_screen (hx : x ≠ 0) (hd : d ≤ 0) :
    screen m s.ε 0 b.μ (d, x) = Ideal.round (d, x) := by
  have hn := rad_dir hx
  have hr := (b.rim_top hn).wide.range.2
  have hl := (b.level_below hn (hd.trans hr)).2
  have h : level m s.ε d ≤ (2 * m)⁻¹ :=
    ((b.mono hn).monotoneOn (hd.trans hr) hr hd).trans_eq (level_zero s)
  exact b.static_screen hx hl (ite_eq_left ((W_ap _ hl hn).trans_le h))

lemma sail_ring (hx : x ≠ 0) :
    b.sail (ringMap s.t s.e d x) = b.frame d (dir x) :=
  b.sail_cell (rad_dir hx)

lemma Sea.factor (hp : b.Sea p) :
    s.ε * W (b.sail p) / yr p = (rimL a.R (yr p) - yr p * p 0)⁻¹ := by
  rw [hp.sail_W, size, mul_inv, ← mul_assoc, mul_inv_cancel₀ s.pos.ne', one_mul,
    div_eq_mul_inv, ← mul_inv, sub_mul, rimR, div_mul_cancel₀ _ hp.ypos.ne',
    mul_comm (p 0) (yr p)]

variable [Static.API] [CurvatureAPI]

lemma score_screen (hx : x ≠ 0) (hd : 1 / 2 < 2 * m - s.ε * d) (hpos : 0 < d)
    (h : a.Runs (ringMap s.t s.e d x)) :
    screen m s.ε 0 b.μ (d, x) = score a s.t (s.e, d, x) := by
  let f := ringMap s.t s.e d
  have hp : b.Sea (f x) := b.sea_cell (rad_dir hx) hd
  have e : b.sail ∘ f =ᶠ[𝓝 x] b.frame d ∘ dir :=
    (eventually_ne_nhds hx).mono fun _ hx => b.sail_ring hx
  have hh : (2 * m)⁻¹ < W ((b.sail ∘ f) x) := by
    rw [e.eq_of_nhds, Function.comp_apply, frame, level, W_ap _ (inv_range hd).2 (rad_dir hx)]
    exact inv_strictAnti₀ (by rarith [hd]) (sub_lt_self _ (mul_pos s.pos hpos))
  have df : DifferentiableAt ℝ f x := (ring_cd hx).differentiableAt one_ne_zero
  have y : yr (f x) = s.e := b.yr_cell (rad_dir hx)
  change pullback (b.frame d ∘ dir) _ x = _
  rw [← (pullback_congr e b.μ).eq_of_nhds,
    pull_eq (b.upper_gt hh).μ.eq_of_nhds, pullback_comp hp.chart.diff df,
    pull_scaled (hp.pull_scaled_σ h), hp.factor b, y]
  rfl

variable [BianchiAPI] [Quiet.EdgeAPI]

lemma joint_screen (hx : x ≠ 0) (hd : 1 / 2 < 2 * m - s.ε * d)
    (h : a.Straight d (lift s.e (orient s.t x))) :
    screen m s.ε 0 b.μ (d, x) = Ideal.round (d, x) := by
  refine b.static_screen hx (inv_range hd).2 ?_
  have j : b.Joint (ringMap s.t s.e d x) :=
    ⟨b.sea_cell (rad_dir hx) hd, by rw [ringMap, sp_tx]; exact h⟩
  rw [← b.sail_ring hx]
  exact j.staticHere.μ.eq_of_nhds

/-! ## Stage address

On a stage horizon, the ray field agrees with that of
the limit horizon in the same chart, by conformality.
-/

def web := b.slab.web a.world

lemma web_top {n : V 3} (hn : rad n = 1) :
    b.web.top n = a.out (a.Q (b.cell (b.last n) n)) := by
  change a.out (b.χ (ap 0 (b.cut.edge n) n)) = _
  rw [b.edge hn, ← frame, (b.last_top hn).wide.χ_frame]

variable [Box.NewsAPI]

lemma valid [AddressAPI] : b.web.Valid :=
  AddressAPI.valid a.ktwo a.clean b.shape b.vacuum fun _ h e =>
    b.atlas.late_transverse b.shape ((by decide : (1 : ℕ∞ω) ≤ 2).trans a.ktwo)
      s.pos h.1 e h.2

lemma same_ray (hp : p ∈ b.web.K) : b.web.ray =ᶠ[𝓝 p] a.web.ray := by
  obtain ⟨⟨q, h, rfl⟩, _⟩ := hp
  filter_upwards [a.world_positive h.1 (b.pos h)]
  rintro _ ⟨_, ht, e⟩
  exact ray_scale ht e

end Stage

/-!
## Sequence of ideal stages

We have all the smallness and buffer lemmas in place to extract
our sequence (with fixed `Turn`).
-/

structure Caravan (a : Canvas) (r : NP.Rig) (m : ℝ) (t : Turn) where
  δ : ℝ
  s : ℕ → Shot
  b (i) : Stage a r m δ (s i)
  turn (i) : (s i).t = t
  small : Tendsto (fun i => (s i).ε) atTop (𝓝 0)
  tiny : Tendsto (fun i => (s i).e) atTop (𝓝 0)

namespace Caravan
variable {a : Canvas} {r : NP.Rig} {m : ℝ} {t : Turn}
variable (c : Caravan a r m t)
variable {x n : V 3}

section
variable [Box.NewsAPI]

lemma roof {δ} (hm : 0.9 < m) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x, rad x = 1 → 1 / 2 < 2 * m - ε * (a.D x + δ) := by
  refine uniform (isCompact_rad_eq 1) fun x hx => ?_
  have h : ContinuousAt (fun z : ℝ × V 3 => 2 * m - z.1 * (a.D z.2 + δ)) (0, x) :=
    continuousAt_const.sub (continuousAt_id.fst.mul
      (((a.D_cd (unit_ne hx)).continuousAt.comp (x := ((0 : ℝ), x)) (f := Prod.snd)
        continuousAt_id.snd).add continuousAt_const))
  exact h.eventually (lt_mem_nhds (by dsimp; linarith only [hm]))

variable [Static.API] [CurvatureAPI] [BianchiAPI] [Quiet.EdgeAPI]

lemma make (n : Neck r) (hd : r.data = a.row.leg.seed.d)
    (hm : 0.9 < m) (t : Turn) : Nonempty (Caravan a r m t) := by
  obtain ⟨δ, hδ⟩ := a.band
  have h : ∀ᶠ s in Shot.small a.R m t, Nonempty (Stage a r m δ s) ∧ s.t = t := by
    filter_upwards [Shot.small_aim, (Shot.far_J.mono_left Shot.small_far).eventually
      (eventually_gt_atTop (threshold n)), Shot.small_e.eventually hδ,
      (Shot.small_ε a.large).eventually (roof (a := a) (δ := δ) hm)] with s ha hl hb h
    exact ⟨⟨⟨hb, ha.1, h, ⟨n, hl, ha.1.seam_lt⟩, hd⟩⟩, ha.2⟩
  obtain ⟨s, hs, h⟩ := Shot.extract a.large hm h
  exact ⟨⟨δ, s, fun i => (h i).1.some, fun i => (h i).2,
    (Shot.small_ε a.large).comp hs, Shot.small_e.comp hs⟩⟩

end

def D (_ : Caravan a r m t) (x) := a.D (t.act x)

lemma nominal (i) : (c.b i).nominal = c.D := by
  funext x
  rw [Stage.nominal, c.turn]; rfl

include c in
lemma large : 0.9 < m := (c.b 0).aim.target

lemma act_ne (t : Turn) (hx : x ≠ 0) : t.act x ≠ 0 := by
  rw [← rad_pos_iff, t.rad_act]; exact rad_pos_iff.mpr hx

/-! ### Edge convergence

This is direct from the regular horizon graph `a.root` in the collar.
-/

section
variable [Box.NewsAPI]

lemma D_pos (hx : x ≠ 0) : 0 < c.D x := a.D_pos (act_ne t hx)

lemma D_cd (hx : x ≠ 0) : ContDiffAt ℝ a.k c.D x :=
  ((a.D_cd (act_ne t hx)).of_le a.kn).comp x t.act.contDiff.contDiffAt

variable [Static.API] [CurvatureAPI] [BianchiAPI]

lemma edge (hx : x ≠ 0) :
    TendsCAt a.k atTop (fun i => depthEdge m (c.s i).ε (c.b i).slab) c.D x := by
  let f (z : ℝ × V 3) := a.root (lift z.1 (orient t z.2))
  have h : ContDiffAt ℝ a.k f (0, x) := by
    refine ContDiffAt.comp (f := fun z : ℝ × V 3 => lift z.1 (orient t z.2)) (g := a.root) _ ?_ ?_
    · rw [lift_zero]; exact (a.rooted (orient_unit hx)).cd.of_le a.kn
    · exact ((contDiffAt_const (c := (1 : ℝ))).add contDiffAt_id.fst).smul
        ((orient_cd (t := t) hx).comp (f := Prod.snd) ((0 : ℝ), x) contDiffAt_id.snd)
  refine (((tendsCAt_const c.tiny).prodMk (tendsCAt_id (x := x))).andThen h.tendsCAt).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually (eventually_ne_nhds hx)] with z hz
    rw [Stage.edge_eq _ hz, Stage.last, Stage.slot, c.turn]; rfl
  · filter_upwards [eventually_ne_nhds hx] with x hx
    dsimp only [f]
    rw [lift_zero, (a.rooted (orient_unit hx)).eq, orient, ← t.dir_act, a.D_dir (act_ne t hx)]
    rfl

end

/-! ### Screen convergence

For depth ≤ 0 use eventual roundness. For depth > 0 use
regularity of `score`, which computes the metric in a uniform
neighborhood near any such limit point of interest.
-/

lemma room (z : ℝ × V 3) (hx : z.2 ≠ 0) :
    ∀ᶠ w : ℕ × ℝ × V 3 in atTop ×ˢ 𝓝 z, w.2.2 ≠ 0 ∧ 1 / 2 < 2 * m - (c.s w.1).ε * w.2.1 := by
  have h := (tendsto_const_nhds (x := 2 * m)).sub
    ((c.small.comp tendsto_fst).mul
      ((continuous_fst.tendsto z).comp tendsto_snd))
  rw [zero_mul, sub_zero] at h
  exact (((continuous_snd.tendsto z).comp tendsto_snd).eventually (eventually_ne_nhds hx)).and
    (h.eventually (lt_mem_nhds (by linarith only [c.large])))

lemma rings {z : ℝ × V 3} (hx : z.2 ≠ 0) :
    Tendsto (fun w : ℕ × ℝ × V 3 => ringMap t (c.s w.1).e w.2.1 w.2.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (ringMap t 0 z.1 z.2)) :=
  without_expected_type
    (ring_total (z := (0, z)) (k := 1) hx).continuousAt.tendsto.comp
      ((c.tiny.comp tendsto_fst).prodMk_nhds (tendsto_snd (f := atTop) (g := 𝓝 z)))

def screens (i) := screen m (c.s i).ε 0 (c.b i).μ

variable [Static.API] [CurvatureAPI] [BianchiAPI]

lemma early [Quiet.EdgeAPI] {z : ℝ × V 3} (hx : z.2 ≠ 0) (hd : z.1 ≤ 0) :
    TendsCAt a.k atTop c.screens Ideal.round z := by
  have g : ContDiffAt ℝ a.k Ideal.round z :=
    (contDiffAt_pullback contDiffAt_const (contDiffAt_dir hx)).comp z contDiffAt_id.snd
  refine g.tendsCAt.congr ?_ .rfl
  rcases hd.lt_or_eq with h | h
  · filter_upwards [c.room z hx, ((continuous_fst.tendsto z).comp tendsto_snd).eventually
      (gt_mem_nhds h)] with w u l
    exact ((c.b w.1).early_screen u.1 l.le).symm
  · have s : ∀ᶠ q in 𝓝 (ringMap t 0 z.1 z.2), a.Straight (q 0) (sp q) := by
      apply a.straight_near
      rw [ringMap, tx_zero, sp_tx, h, lift_zero]
      exact a.straight_zero (a.unit_launch (orient_unit hx))
    filter_upwards [c.room z hx, (c.rings hx).eventually s] with w u v
    refine ((c.b w.1).joint_screen u.1 u.2 ?_).symm
    rw [ringMap, tx_zero, sp_tx] at v
    rwa [c.turn]

variable [Box.NewsAPI]

lemma late {z : ℝ × V 3} (hx : z.2 ≠ 0) (hd : 0 < z.1)
    (hl : z.1 < a.limit (orient t z.2)) :
    TendsCAt a.k atTop c.screens Ideal.round z := by
  have un : rad (orient t z.2) = 1 := orient_unit hx
  have h : a.Runs (ringMap t 0 z.1 z.2) := by
    rw [ringMap, lift_zero]
    exact (show a.Cal _ _ from ⟨un, hd.le, hl⟩).runs
  have g := score_cd (a := a) hx h
  have u := (continuous_fst.tendsto z).eventually (lt_mem_nhds hd)
  refine (((tendsCAt_const c.tiny).prodMk (tendsCAt_id (x := z))).andThen g.tendsCAt).congr ?_ ?_
  · filter_upwards [c.room z hx, tendsto_snd.eventually u, (c.rings hx).eventually h.near]
      with w r p v
    have e := (c.b w.1).score_screen r.1 r.2 p
    rw [c.turn] at e
    exact (e v).symm
  · have t := ((a.limit_cd (unit_ne un)).comp _ (orient_cd hx)).continuousAt.tendsto.comp
      (continuous_snd.tendsto z)
    filter_upwards [u, (continuous_fst.tendsto z).eventually_lt t hl,
      (continuous_snd.tendsto z).eventually (eventually_ne_nhds hx)] with w p h n
    exact score_zero n ⟨orient_unit n, p.le, h⟩

variable [Quiet.EdgeAPI]

lemma start [SecondAPI] (i) :
    Start a.k m (c.s i).ε (c.b i).slab (c.b i).fields c.D c.δ r a.row.sample a.row.mass :=
  c.nominal i ▸ (c.b i).start

lemma gathers [SecondAPI] : Gathers a.k m (fun i => (c.s i).ε) (fun _ => 0)
    (fun i => (c.b i).μ) c.D c.δ where
  small := c.small
  margin := (c.b 0).band.margin
  depth_pos hn := c.D_pos (unit_ne hn)
  cd hn := c.D_cd (unit_ne hn)
  buffered i := (c.start i).buffered
  tends {n d} hn hd := by
    rcases le_or_gt d 0 with h | h
    · exact c.early (unit_ne hn) h
    · refine c.late (unit_ne hn) h ?_
      change d < a.limit (orient t n)
      rw [orient, dir_eq hn]
      exact hd.2.trans_lt ((c.b 0).band.far ((t.rad_act n).trans hn))

/-!
## Ready strand

Finally read out the horizon address limit. This is C⁰ convergence;
it follows from the agreement of ray fields and the convergence
(in slab coordinates) of the horizon edge point.
-/

def strand : Strand where
  ε i := (c.s i).ε
  b i := (c.b i).slab
  g i := (c.b i).fields
  D := c.D
  δ := c.δ

variable [AddressAPI]

lemma addr (hn : rad n = 1) :
    Tendsto (fun z : ℕ × V 3 => (c.b z.1).web.addr z.2)
      (atTop ×ˢ 𝓝[{x | rad x = 1}] n) (𝓝 (a.web.addr (t.act n))) := by
  have un := (t.rad_act n).trans hn
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[{x | rad x = 1}] n
  have ev : ∀ᶠ z in l, rad z.2 = 1 := tendsto_snd.eventually self_mem_nhdsWithin
  refine WebAPI.extrapolate (l := l) (W := fun z => (c.b z.1).web) a.valid
    (Eventually.of_forall fun z => ⟨(c.b z.1).valid, fun _ => (c.b z.1).same_ray⟩)
    un ev ?_
  have h : Tendsto (fun z => (c.b z.1).slot z.2) l (𝓝 (t.act n)) := by
    have x : Tendsto Prod.snd l (𝓝 n) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have g := (tendsto_const_nhds (x := (1 : ℝ)) |>.add (c.tiny.comp (tendsto_fst (g := _)))).smul
      ((t.act.continuous.tendsto n).comp x)
    simpa [Stage.slot, lift, c.turn] using g

  have cr := a.rooted un
  have g := (cr.cd.continuousAt.tx continuousAt_id).tendsto.comp h
  change Tendsto (fun z => (c.b z.1).cell ((c.b z.1).last z.2) z.2) l
    (𝓝 (tx (a.root (t.act n)) (t.act n))) at g
  rw [cr.eq] at g
  have cq := (a.spine_runs (a.spine_end un)).cd.continuousAt
  exact ((a.out_n _).cont.tendsto.comp (cq.tendsto.comp g)).congr'
    (ev.mono fun z hz => ((c.b z.1).web_top hz).symm)

lemma ready [SecondAPI] : Ready a.k m c.strand r a.row.sample a.row.mass (a.web.addr ∘ t.act) where
  start := c.start
  gathers := c.gathers
  edge hn := c.edge (unit_ne hn)
  addr := c.addr

end Caravan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Beacon.SourceSunrise
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Arc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Impl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Topology.Instances.AddCircle.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult

/-!
# Emitter profiles

From arc tracks (seam clock and affine increment asymptotics, tracking
of slope data), read off

* remaining-parameter asymptotics with phase;
* a signed periodic curvature profile in negative log remaining
  parameter (vanishing error suffices here);
* position and momentum tracking against the limiting null ray.

Then use emitter theory (including Jacobi collapse) in the chamber
chart and transfer the diagnostics to obtain the two marked emitters
and timelike arc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Beacon

set_option autoImplicit false

noncomputable section

section

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

open SmoothBranching
open SmoothBranching.Emitter SmoothBranching.Slope SmoothBranching.World
open scoped Matrix

/-!
## Reading profiles from window limits

If `r(nT+u) → R(u)` on windows (continuous convergence), the two
endpoints give the same R. We'll have two such limits:

* a normalized curvature;
* the error between negative log remaining parameter and a multiple
  of the calendar.

The error changes phase, but in the limit the new phase variable is
still an increasing parametrization of the period.
-/

lemma periodic {T d : ℝ} {y K : ℝ → ℝ} (ht : 0 < T) (hd : 0 < d)
    (my : StrictMonoOn y (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (ey : y T = y 0 + d) (ck : ContinuousOn K (Icc 0 T)) (ek : K T = K 0) :
    ∃ F, Continuous F ∧ Function.Periodic F d ∧ ∀ u ∈ Icc 0 T, F (y u) = K u := by
  have : Fact (0 < d) := ⟨hd⟩
  let f := AddCircle.liftIco d (y 0) (K ∘ Function.invFunOn y (Icc 0 T))
  have left := left_mem_Icc.mpr ht.le
  have read (u) (hu : u ∈ Icc 0 T) (h : u < T) : f (y u) = K u := by
    have h' : y u ∈ Ico (y 0) (y 0 + d) :=
      ⟨my.monotoneOn left hu hu.1, ey ▸ my hu (right_mem_Icc.mpr ht.le) h⟩
    exact (AddCircle.liftIco_coe_apply h').trans (congrArg K (my.injOn.leftInvOn_invFunOn hu))
  have all (u) (hu : u ∈ Icc 0 T) : f (y u) = K u := by
    rcases hu.2.lt_or_eq with lt | rfl
    · exact read u hu lt
    · rw [ey, AddCircle.coe_add_period, ek, read 0 left ht]
  have π : Topology.IsQuotientMap (fun u : Icc 0 T => (y u : AddCircle d)) := by
    refine .of_surjective_continuous ?_ ((AddCircle.continuous_mk' d).comp cy.domRestrict)
    intro z
    have iv := intermediate_value_Icc ht.le cy
    rw [ey] at iv
    obtain ⟨u, hu, e⟩ := iv (Ico_subset_Icc_self (AddCircle.equivIco d (y 0) z).property)
    refine ⟨⟨u, hu⟩, ?_⟩
    change (y u : AddCircle d) = _
    rw [e, AddCircle.coe_equivIco]
  have cf : Continuous f := π.continuous_iff.mpr
    (ck.domRestrict.congr (fun u => (all u u.property).symm))
  exact ⟨fun t => f (t : ℝ), cf.comp (AddCircle.continuous_mk' d),
    fun t => congrArg f (AddCircle.coe_add_period _ _), all⟩

variable {ρ : ℝ} {p : Emitter.Profile} {s : Station p} {g : MatField}

local notation "I" => uIcc 0 p.P

def Reads (p : Emitter.Profile) (r R : ℝ → ℝ) : Prop :=
  ∀ u ∈ uIcc 0 p.P, Tendsto (fun q : ℕ × ℝ => r (p.a q.1 + q.2)) (atTop ×ˢ 𝓝 u) (𝓝 (R u))

namespace Reads

variable {r R : ℝ → ℝ} (h : Reads p r R)
include h

lemma point (u) (hu : u ∈ I) :
    Tendsto (fun n => r (p.a n + u)) atTop (𝓝 (R u)) := by
  have hv : Tendsto (fun n : ℕ => (n, u)) atTop (atTop ×ˢ 𝓝 u) :=
    tendsto_id.prodMk tendsto_const_nhds
  refine ((h u hu).comp hv).congr fun n => ?_
  simp only [Function.comp_apply]

lemma endpoint : R p.P = R 0 := by
  refine tendsto_nhds_unique (h.point _ right_mem_uIcc) ?_
  refine ((h.point _ left_mem_uIcc).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
  simp only [Function.comp_apply, add_zero, p.a_succ]

lemma continuous : ContinuousOn R I := by
  intro u hu
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε he =>
    eventually_nhdsWithin_iff.mpr ?_
  have ht := (h u hu).comp (tendsto_snd.prodMk tendsto_fst)
  filter_upwards [(ht.eventually (Metric.closedBall_mem_nhds _ he)).curry] with v hv hI
  exact Metric.isClosed_closedBall.mem_of_tendsto (h.point v hI) hv

lemma bounded (hg : GoodBasic p s g ρ) : ∃ C, ∀ᶠ t in atTop, |r t| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.bddAbove_image h.continuous.abs
  have ht : Tendsto r atTop (𝓝ˢ (R '' I)) := hg.tendsto fun u hu =>
    ((h u hu).mono_left (prod_mono_right _ nhdsWithin_le_nhds)).mono_right
      (nhds_le_nhdsSet (mem_image_of_mem R hu))
  exact ⟨C + 1, ht.eventually (mem_nhdsSet_iff_forall.mpr (by
    rintro _ ⟨u, hu, rfl⟩
    have he : |R u| ≤ C := hC (mem_image_of_mem _ hu)
    exact continuous_abs.continuousAt.eventually (ge_mem_nhds (lt_add_of_le_of_pos he one_pos))))⟩

end Reads

/-- Readings of `r` and `k` on calendar windows (`r` is calendar
error) give a profile of `k` in phase `d*t - r t`. -/
lemma read_profile (hg : GoodBasic p s g ρ) {r R k K : ℝ → ℝ}
    (hr : Reads p r R) (hk : Reads p k K)
    (my : StrictMonoOn (fun u => p.d * u - R u) I) :
    ∃ F, Continuous F ∧ Function.Periodic F (p.d * p.P) ∧
      (∀ u ∈ I, F (p.d * u - R u) = K u) ∧
      Tendsto (fun t => k t - F (p.d * t - r t)) atTop (𝓝 0) := by
  have q := periodic hg.period (mul_pos hg.d_pos hg.period)
    (y := fun u => p.d * u - R u) (K := K)
  rw [← uIcc_of_le hg.period.le] at q
  obtain ⟨F, c, per, eq⟩ := q my
    ((continuousOn_const.mul continuousOn_id).sub hr.continuous)
    (by rw [hr.endpoint]; ring) hk.continuous hk.endpoint
  refine ⟨F, c, per, eq, hg.tendsto fun u hu => ?_⟩
  have y := (tendsto_snd.const_mul p.d).sub (hr u hu)
  have f := (hk u hu).sub ((c.tendsto _).comp y)
  rw [eq u hu, sub_self] at f
  refine (f.mono_left (prod_mono_right _ nhdsWithin_le_nhds)).congr fun w => ?_
  simp only [Function.comp_apply]
  rw [← per.nat_mul w.1 (p.d * w.2 - _)]
  congr 2
  rw [Emitter.Profile.a]
  ring

/-! ## Windows of a track -/

/-- A chamber, a model and a shot from the arc. `A` sets window
length unit; `D` sets the clock normalization. -/
structure Study (ρ : ℝ) (s : Station p) (g : MatField) (a A D : ℝ)
    (i : Bool) (T : Track) : Prop where
  model : Core.Emit.Refined ρ p s g
  orbit : Core.Emit.Strong p s g a i D T
  A_pos : 0 < A
  D_pos : 0 < D
  L (n) : s.L n = A * Real.exp (-ρ * p.a n)

variable {a A D : ℝ} {i : Bool} {T : Track}

def time (p : Emitter.Profile) (x : ℕ × ℝ) := p.a x.1 + x.2
def site (p : Emitter.Profile) (T : Track) (x : ℕ × ℝ) := tx x.2 (T.η (time p x)).1

lemma plus (x : ℕ × ℝ) : tx (p.a x.1) 0 + site p T x = T.pos (time p x) := by
  rw [site, ← tx_add, zero_add]
  rfl

lemma log_theta (hg : GoodBasic p s g ρ) (n : ℕ) :
    Real.log (s.θ ^ n) = -p.d * p.a n := by
  rw [Real.log_pow, (div_eq_iff hg.period.ne').mp hg.d_eq, Emitter.Profile.a]
  ring

namespace Study

variable (h : Study ρ s g a A D i T)
include h

lemma elapsed (u : ℝ) : Tendsto (time p) (atTop ×ˢ 𝓝 u) atTop :=
  (h.model.a_tendsto.comp tendsto_fst).atTop_add tendsto_snd

lemma visit (u) (hu : u ∈ I) : Tendsto (site p T) (atTop ×ˢ 𝓝 u) (𝓝 (s.pos u)) :=
  ((txCLE 3).continuous.tendsto _).comp (tendsto_snd.prodMk_nhds (h.orbit.track u hu).fst_nhds)

lemma on_window (u) (hu : u ∈ I) :
    Coord.TendsMetricAt 2 (atTop ×ˢ 𝓝 u) (fun x : ℕ × ℝ => s.window g x.1) s.g (s.pos u) :=
  (h.model.conv u hu _ (h.model.stays.mem u hu)).reindex tendsto_fst

/-!
## Remaining-parameter profile on a window

The ratio of successive seam readings has limit θ. Divide the increment
limit by 1−θ to get the seam calibration, then subtract each phase's
increment to get a remaining-time reading `left`.
-/

lemma calibrated :
    Tendsto (fun n => -T.param (p.a n) / s.θ ^ n) atTop
      (𝓝 (D * aff s.g 0 s.z p.P / (1 - s.θ))) := by
  have inc := (h.orbit.tends _ right_mem_uIcc).snd_nhds.comp
    (tendsto_id.prodMk tendsto_const_nhds)
  have rem := (tendsto_const_nhds (x := (1 : ℝ))).sub h.orbit.remaining_ratio.tends
  have ne := sub_ne_zero.mpr h.model.theta_lt.ne'
  refine (inc.div rem ne).congr' ?_
  filter_upwards [rem.eventually_ne ne, h.orbit.remaining_ratio.pos] with n hn hp
  simp only [Pi.div_apply, Function.comp_apply, id_eq]
  rw [div_eq_iff hn, p.a_succ, div_mul_eq_mul_div, mul_sub, mul_one,
    mul_div_cancel₀ _ hp.ne']
  ring

def left (s : Station p) (D u : ℝ) :=
  D * aff s.g 0 s.z p.P / (1 - s.θ) - D * aff s.g 0 s.z u

lemma remaining (u) (hu : u ∈ I) :
    Tendsto (fun x => -T.param (time p x) / s.θ ^ x.1)
      (atTop ×ˢ 𝓝 u) (𝓝 (left s D u)) := by
  refine ((h.calibrated.comp tendsto_fst).sub (h.orbit.tends u hu).snd_nhds).congr fun x => ?_
  rw [time, Function.comp_apply]
  ring

section
variable [Slope.API] [Slope.AffAPI]

lemma anti : StrictAntiOn (left s D) I := by
  intro u hu v hv lt
  have lu := h.model.stay.lives.sub hu
  have lv := h.model.stay.lives.sub hv
  rw [left, left, sub_lt_sub_iff_left, mul_lt_mul_iff_right₀ h.D_pos,
    lu.aff_comp lv]
  exact lt_add_of_pos_right _ (mul_pos (theta_pos ..) ((lu.move lv).aff_pos lt))

lemma positive (u) (hu : u ∈ I) : 0 < left s D u := by
  refine lt_of_lt_of_le ?_ (h.anti.antitoneOn hu right_mem_uIcc ?_)
  · have hp := mul_pos h.D_pos (h.model.stay.lives.aff_pos h.model.period)
    rw [left, sub_pos, lt_div_iff₀ (sub_pos.mpr h.model.theta_lt)]
    exact mul_lt_of_lt_one_right hp (sub_lt_self _ h.model.θ_pos)
  · exact ((uIcc_of_le h.model.period.le) ▸ hu : u ∈ Icc 0 p.P).2

/-- Log clock error reads `log(left) + d*u` at phase `u`. -/
lemma clock :
    Reads p (fun t => Real.log (-T.param t) + p.d * t)
      (fun u => Real.log (left s D u) + p.d * u) := by
  intro u hu
  refine (((h.remaining u hu).log (h.positive _ hu).ne').add
    (tendsto_snd.const_mul p.d)).congr' ?_
  filter_upwards [(h.elapsed u).eventually (eventually_ge_atTop T.t₀)] with x hx
  have ht := neg_pos.mpr (h.orbit.param_neg _ hx)
  rw [Real.log_div ht.ne' (pow_ne_zero _ h.model.θ_pos.ne'),
    log_theta h.model.toGoodBasic, time]
  ring
end

/-! ## Curvature profile -/

lemma curvature (u) (hu : u ∈ I) :
    Tendsto (fun x : ℕ × ℝ => s.L x.1 ^ 4 * Coord.K g (T.pos (time p x)))
      (atTop ×ˢ 𝓝 u) (𝓝 (Coord.K s.g (s.pos u))) := by
  have on := h.on_window u hu
  refine (k_limit on.tends on.metric.det_ne (h.visit u hu)).congr fun x => ?_
  rw [Station.window, k_win (h.model.scale _).ne', plus]

local notation "γ" => 4 * ρ / p.d

lemma adjustment (n) :
    (s.θ ^ n) ^ γ * A ^ 4 = s.L n ^ 4 := by
  rw [Real.rpow_def_of_pos (pow_pos h.model.θ_pos _),
    log_theta h.model.toGoodBasic, h.L, mul_pow, ← Real.exp_nat_mul, mul_comm]
  congr 2
  have hd := h.model.d_pos
  push_cast
  field_simp

section
variable [Slope.API] [Slope.AffAPI]

lemma signed :
    Reads p (fun t => (-T.param t) ^ γ * Coord.K g (T.pos t))
      (fun u => left s D u ^ γ / A ^ 4 * Coord.K s.g (s.pos u)) := by
  intro u hu
  refine ((((h.remaining u hu).rpow_const (.inl (h.positive _ hu).ne')).div_const (A ^ 4)).mul
    (h.curvature u hu)).congr' ?_
  filter_upwards [(h.elapsed u).eventually (eventually_ge_atTop T.t₀)] with x hx
  have ht := neg_pos.mpr (h.orbit.param_neg _ hx)
  rw [Real.div_rpow ht.le (pow_pos h.model.θ_pos _).le, div_div, h.adjustment,
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (h.model.scale _).ne'), time]

lemma both :
    ∃ F, Continuous F ∧ Function.Periodic F (p.d * p.P) ∧
      (∃ x, 0 < F x) ∧ (∃ x, F x < 0) ∧
      Tendsto (fun t => (-T.param t) ^ γ * Coord.K g (T.pos t) -
        F (-Real.log (-T.param t))) atTop (𝓝 0) := by
  obtain ⟨F, c, per, eq, lim⟩ := read_profile h.model.toGoodBasic h.clock h.signed (by
    intro u hu v hv lt
    dsimp only
    have hl := Real.log_lt_log (h.positive _ hv) (h.anti hu hv lt)
    linarith only [hl])
  have turns (z : ℂ) (hz : ‖z‖ = 1) : ∃ x, ∃ b > 0, F x = b * z.re := by
    obtain ⟨_, _, sub, rot⟩ := h.model.curvature.winds rfl
    obtain ⟨u, hu, e⟩ := rot.covers z hz
    have hu' := Icc_subset_uIcc (sub hu)
    have hn := norm_pos_iff.mpr (rot.2.2.1 _ hu)
    have hl := h.positive _ hu'
    have ha := h.A_pos
    have hp : 0 < left s D u ^ γ / A ^ 4 := by positivity
    dsimp only at hn
    refine ⟨_, _, mul_pos hp hn, (eq u hu').trans ?_⟩
    rw [← e, phase, Complex.div_ofReal_re, mul_assoc, mul_div_cancel₀ _ hn.ne']
    rfl
  refine ⟨F, c, per, ?_, ?_, lim.congr (fun t => ?_)⟩
  · obtain ⟨x, b, hb, e⟩ := turns 1 (by simp)
    exact ⟨x, e.symm ▸ mul_pos hb (by simp)⟩
  · obtain ⟨x, b, hb, e⟩ := turns (-1) (by simp)
    exact ⟨x, e.symm ▸ mul_neg_of_pos_of_neg hb (by simp)⟩
  · rw [sub_add_eq_sub_sub_swap, sub_self, zero_sub]

end
end Study

/-! ## Model ray and momentum -/

lemma momentum_ne {g : Mat 4 4} (hd : g.det ≠ 0) {v} (hp : 0 < v 0)
    (hv : bil g v v = 0) : sp (g *ᵥ v) ≠ 0 := by
  intro hz
  rw [bil, dotProduct, Fin.sum_univ_succ] at hv
  change v 0 * (g *ᵥ v) 0 + sp v ⬝ᵥ sp (g *ᵥ v) = _ at hv
  rw [hz, dotProduct_zero, add_zero] at hv
  have h := tx_sp (g *ᵥ v)
  rw [hz, (mul_eq_zero.mp hv).resolve_left hp.ne', tx_zero_zero] at h
  have inv : v = 0 := by
    rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hd),
      ← Matrix.mulVec_mulVec, ← h, Matrix.mulVec_zero]
  rw [inv] at hp
  exact (lt_irrefl (0:ℝ)) hp

def star (s : Station p) : Source where
  g := s.g
  x t := (s.red t).1
  v t := (theta s.g 0 s.z t)⁻¹ • vec (s.red t)

variable {c : Core}

lemma differential [Slope.API] [Slope.AffAPI] {t}
    (ht : Lives s.g 0 s.z t) :
    let m := star s
    0 < m.v t 0 ∧
    HasDerivAt m.p ((m.v t 0)⁻¹ • m.v t) t ∧
    HasDerivAt m.v ((m.v t 0)⁻¹ • -Coord.christApply m.g (m.p t) (m.v t) (m.v t)) t := by
  dsimp only [Source.p, star]
  rw [Pi.smul_apply, smul_eq_mul, show vec (s.red t) 0 = 1 from rfl, mul_one, inv_inv]
  have hp := theta_pos s.g 0 s.z t
  rw [smul_inv_smul₀ hp.ne', Coord.christApply_smul_left, smul_neg,
    smul_inv_smul₀ hp.ne', Coord.christApply_smul_right]
  refine ⟨inv_pos.mpr hp, ht.deriv_pos, ?_⟩
  refine ((ht.theta_deriv.inv hp.ne').smul ht.deriv_vec).congr_deriv ?_
  have eq (q : ℝ) : -(theta s.g 0 s.z t * q) / theta s.g 0 s.z t ^ 2 =
      -((theta s.g 0 s.z t)⁻¹ * q) := by field_simp
  rw [Pi.inv_apply, eq, neg_smul, mul_smul, smul_add, add_neg_cancel_right, smul_neg]
  rfl

lemma valid [Slope.API] [Slope.AffAPI] {s : Station (profile c)}
    (h : Core.Emit.Refined ρ (profile c) s c.gi) :
    (star s).Valid c ρ := by
  have red : s.red c.T = s.red 0 := h.fixed.trans s.red_zero.symm
  have fixed : (star s).x c.T = (star s).x 0 := congrArg Prod.fst red
  have scale : (star s).v c.T = Real.exp (c.decay * c.T) • (star s).v 0 := by
    have log : Real.log s.θ = -c.decay * c.T := (div_eq_iff h.period.ne').mp h.d_eq
    have exp : Real.exp (c.decay * c.T) = s.θ⁻¹ := by
      rw [← Real.exp_log h.θ_pos, log, neg_mul, Real.exp_neg, inv_inv]
    dsimp only [star]
    rw [theta_refl, inv_one, one_smul, exp, red]
    rfl
  have null (t) (ht : t ∈ Icc 0 c.T) : bil (s.g (s.pos t)) ((star s).v t) ((star s).v t) = 0 := by
    have ray := (h.stay.lives.sub (Icc_subset_uIcc ht)).b_flow
    rw [h.null, zero_mul, b, neg_eq_zero] at ray
    change bil (s.g (s.pos t)) (vec (s.red t)) (vec (s.red t)) = 0 at ray
    dsimp only [star]
    rw [bil_smul_smul, ray, mul_zero]
  refine ⟨?_, h.periodic, ?_, ?_, fixed, scale, ?_, ?_⟩
  · obtain ⟨A, ha, hL⟩ := h.scale_exact
    have ew : s.window c.gi = fun n : ℕ => Coord.window c.gi (n * c.T)
        (A * Real.exp (-ρ * (n * c.T))) := by funext n; rw [Station.window, hL]; rfl
    exact ⟨A, ha, fun q hq => ⟨by rw [← ew]; exact (h.tends q hq).tends, h.sliced q hq⟩⟩
  · intro t ht
    have leg := h.stay.sub (Icc_subset_uIcc ht)
    exact ⟨leg.finish, null t ht, differential leg.lives⟩
  · exact (congrArg Prod.fst s.red_zero).trans h.pos
  · intro t ht
    have leg := h.stay.lives.sub (Icc_subset_uIcc ht)
    exact momentum_ne leg.finish.det_ne (differential (s := s) leg).1 (null t ht)
  · have eqp : (star s).p c.T = tx c.T 0 + (star s).p 0 := by
      rw [Source.p, Source.p, ← tx_add, zero_add, add_zero, fixed]
    have eqg : (star s).g ((star s).p c.T) =
        Real.exp (-ρ * c.T) ^ 2 • (star s).g ((star s).p 0) := eqp ▸ h.periodic _
    rw [Source.momentum, Source.momentum, scale, eqg, Matrix.smul_mulVec,
      Matrix.mulVec_smul, smul_smul, sp_smul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring

namespace Study
open SmoothBranching.Extensions

variable (h : Study ρ s g a A D i T)
include h

/-!
Convert velocity and momentum to physical scales. In seam units,
actual momentum differs by a factor A²/D from reference momentum
(in the limit after dividing out model frequency change).
-/

lemma units (n) :
    Real.exp ((2 * ρ - p.d) * p.a n) =
      A ^ 2 * ((s.L n) ^ 2)⁻¹ * s.θ ^ n := by
  rw [h.L, mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h.A_pos.ne'),
    one_mul, ← Real.exp_nat_mul, ← Real.exp_neg,
    ← Real.exp_log (pow_pos h.model.θ_pos n), log_theta h.model.toGoodBasic, ← Real.exp_add]
  congr 1
  push_cast
  ring

lemma velocity [Slope.API] (u) (hu : u ∈ I) :
    Tendsto (fun x : ℕ × ℝ => s.θ ^ x.1 • T.vel (time p x))
      (atTop ×ˢ 𝓝 u) (𝓝 (D⁻¹ • (star s).v u)) := by
  have hz := ((Slope.contDiff_vec (k := 0)).continuous.tendsto _).comp (h.orbit.track u hu)
  have ht := (h.orbit.tends u hu).fst_nhds
  dsimp only at ht
  dsimp only [star]
  rw [smul_smul, ← mul_inv]
  refine ((ht.inv₀ (mul_pos h.D_pos (theta_pos ..)).ne').smul hz).congr fun x => ?_
  rw [Track.vel, smul_smul, inv_div, div_eq_mul_inv]
  rfl

lemma momentum [Slope.API] (u) (hu : u ∈ I) :
    Tendsto (fun x : ℕ × ℝ => Real.exp ((2 * ρ - p.d) * p.a x.1) •
        sp (g (T.pos (time p x)) *ᵥ T.vel (time p x)))
      (atTop ×ˢ 𝓝 u) (𝓝 ((A ^ 2 * D⁻¹) • (star s).momentum u)) := by
  have hz := (h.on_window u hu).tends.tendsto_apply (h.visit u hu)
  have hy := hz.matrix_mulVec (h.velocity u hu)
  have cs : Continuous (sp : V 4 → V 3) := (txCLE 3).symm.continuous.snd
  rw [Source.momentum, ← smul_smul, ← sp_smul, ← Matrix.mulVec_smul]
  refine (((cs.tendsto _).comp hy).const_smul (A ^ 2)).congr fun x => ?_
  rw [Function.comp_apply, Station.window, Coord.window, plus, Matrix.smul_mulVec,
    Matrix.mulVec_smul, sp_smul, sp_smul, h.units, smul_smul, smul_smul]

end Study

/-!
## Back to physical scale and parameter

Lift the track using the identity chart on the chamber, then
transfer asymptotics along the affine parametrization (with
singular end at zero).
-/

local notation "G" => Lor.ofSlice c.gi
local notation "φ" => Mfd.chart (flat 4) 0

lemma realize (h : Setup ρ c) : ∃ U, Realizes (profile c) φ G U c.gi := by
  let U := interior {p | ContDiffAt ℝ 2 c.gi p ∧ Sliced (c.gi p)}
  have hm (t : ℝ) (ht : 0 ≤ t) (x) (hx : x ∈ disk) : tx t x ∈ U := by
    have he := h.reg (tx t x) ⟨ht, (sp_tx t x).symm ▸ hx⟩
    exact mem_interior_iff_mem_nhds.mpr ((he.1.eventually (by decide)).and he.2)
  have hs (p) (hp : p ∈ U) : Sliced (c.gi p) := (interior_subset hp).2
  refine ⟨U, ?_, reg_flat.isChart 0, ?_, ?_⟩
  · exact Lor.regular_ofSlice hs isOpen_interior
      (fun p hp => (interior_subset hp).1.contDiffWithinAt)
  · filter_upwards [eventually_ge_atTop 0] with t ht x hx
    rw [Lor.inChart_flat 0]
    exact ⟨trivial, hm t ht x hx, EventuallyEq.rfl⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht x hx
    exact hs _ (hm t ht x hx)

lemma inside {x : V 4} (ht : 0 < x 0) (hx : sp x ∈ interior disk) :
    x ∈ interior iCoords :=
  mem_interior_iff_mem_nhds.mpr <|
    (((continuous_apply _).tendsto x).eventually (le_mem_nhds ht)).and
      (((txCLE 3).symm.continuous.snd.tendsto x) (mem_interior_iff_mem_nhds.mp hx))

/-- Data per arc emitter. -/
structure Diagnostic (c : Core) (ρ : ℝ) (m : Source) (a b : ℝ) (T : Track)
    (i : Bool) (x : Carrier) : Prop where
  good : x.Good (Lor.ofSlice c.gi) ρ c.T c.decay i
  tracks : Tracks x m c ρ a b
  launch : launch x = Core.Emit.launch T
  plus (B) : ∃ᶠ t in 𝓝[<] 0, B < x.k (Lor.ofSlice c.gi) t
  minus (B) : ∃ᶠ t in 𝓝[<] 0, x.k (Lor.ofSlice c.gi) t < B

section
variable [Slope.API] [Slope.AffAPI]
variable [KAPI] [ConnectAPI] [JacobiAPI] [WindsAPI]

lemma Study.diagnostic {s : Station (profile c)} (h : Study ρ s c.gi a A D i T)
    {U} (r : Realizes (profile c) φ G U c.gi) (ha : 0 < a)
    (placed : ∀ t ≥ a, ∀ x ∈ disk, Placed φ G U c.gi (tx t x)) :
    ∃ x, Diagnostic c ρ (star s) a (A ^ 2 * D⁻¹) T i x := by
  have orbit := h.orbit
  have start := orbit.start
  subst a
  obtain ⟨g, lift, em, tip, -⟩ :=
    orbit.emits r h.model.toGoodBasic h.model.curvature placed
  let x : Carrier := ⟨T.param T.t₀, g⟩
  have base t (ht : t ∈ T.dom) : x.base (T.param t) = T.pos t := lift.base ht
  have vel t (ht : t ∈ T.dom) : (x.γ (T.param t)).vec = T.vel t := by
    have hv := lift.vel ht
    change jac (flat 4) (flat 4) id _ *ᵥ _ = _ at hv
    rw [jac_id, Matrix.one_mulVec] at hv
    exact hv
  have pos t (ht : t ∈ T.dom) : x.time (T.param t) = t :=
    congrArg (· 0) (base t ht)
  have lo : T.t₀ ∈ T.dom := self_mem_Ici
  have int t (ht : t ∈ T.dom) : x.base (T.param t) ∈ interior iCoords := by
    rw [base _ ht]
    exact inside (ha.trans_le ht) ((sp_tx _ _).symm ▸ orbit.inside t ht)
  have dom : T.param '' T.dom = Ico x.a 0 := orbit.image
  -- Continuity back to the left endpoint.
  have cont : ContinuousOn (fun s => (x.base s, (x.γ s).vec)) (Ico x.a 0) := by
    obtain ⟨p, v, geo, pair⟩ := orbit.geo
    rw [← dom]
    have hh : ContinuousOn (fun s => (p s, v s)) (T.param '' T.dom) :=
      fun t ht => ((geo t ht).2.1.continuousWithinAt).prodMk
        (geo t ht).2.2.continuousWithinAt
    apply hh.congr
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [base _ ht, vel _ ht, (pair t ht).1, (pair t ht).2]
  refine ⟨x, ⟨?_, ?_, ?_, tip.2, ?_⟩, ⟨pos _ lo, int _ lo, ?_, ?_⟩,
    Prod.ext (base _ lo) (vel _ lo), ?_, ?_⟩
  · refine {em with mem := ?_, winds := by simp}
    intro s hs
    obtain ⟨t, ht, rfl⟩ := dom.symm.subset (Ioo_subset_Ico_self hs)
    exact int _ ht
  · obtain ⟨C, hc⟩ := h.clock.bounded h.model.toGoodBasic
    rw [← orbit.map]
    refine ⟨C, eventually_map.mpr ?_⟩
    filter_upwards [hc, eventually_ge_atTop T.t₀] with t ht ht'
    rw [pos _ ht']
    exact ht
  · intro b hb
    have cc : ContinuousOn (x.k G) (Ico x.a 0) := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := dom.symm.subset hs
      have m : x.base (T.param t) ∈ U := lift.inU ht
      exact (r.regular.kretsch_continuousAt m).comp_continuousWithinAt (cont _ hs).fst
    obtain ⟨C, hc⟩ := (isCompact_Icc (a := x.a) (b := b)).bddAbove_image
      (cc.abs.mono fun _ hs => ⟨hs.1, hs.2.trans_lt hb⟩)
    exact ⟨C, fun s hs => hc ⟨s, Ioc_subset_Icc_self hs, rfl⟩⟩
  · obtain ⟨F, cts, per, hp, hn, lim⟩ := h.both
    rw [← orbit.map]
    refine ⟨F, cts, per, hp, hn, tendsto_map'_iff.mpr (lim.congr' ?_)⟩
    filter_upwards [eventually_ge_atTop T.t₀] with t ht
    rw [Function.comp_apply, Carrier.k, k_flat, base _ ht]
    rfl
  · have neg : x.a < 0 := em.neg
    refine (cont x.a (left_mem_Ico.mpr neg)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    exact mem_of_superset (Ioo_mem_nhdsGT neg) Ioo_subset_Ico_self
  · refine ⟨T.param, fun t ht => ⟨⟨orbit.strictMono lo ht.le ht, orbit.param_neg _ ht.le⟩,
      pos _ ht.le⟩, fun u hu => ?_⟩
    have h' := Icc_subset_uIcc hu
    refine ((orbit.track u h').fst_nhds.prodMk_nhds (h.momentum u h')).congr' ?_
    filter_upwards [(h.elapsed u).eventually (eventually_ge_atTop T.t₀)] with q hq
    dsimp only
    change T.t₀ ≤ q.1 * c.T + q.2 at hq
    rw [base _ hq, vel _ hq]
    simp only [Track.pos, Slope.pos, sp_tx]
    rfl
  · intro B
    simpa only [x, Carrier.k, Carrier.base, one_mul] using
      (em.winds rfl).signedK r.regular (fun _ => em.mem _) abs_one B
  · intro B
    simpa only [x, Carrier.k, Carrier.base, neg_one_mul, neg_lt_neg_iff] using
      (em.winds rfl).signedK r.regular (fun _ => em.mem _)
        (by simp : |(-1:ℝ)| = 1) (-B)

variable [Core.Emit.ArcAPI]

/-- Mark one member of the timelike arc; its momentum profile
has the same normalization as the null emitter's. -/
lemma valuable (h : Setup ρ c) : ∃ b : Beacon, b.Valuable c ρ := by
  obtain ⟨U, r⟩ := realize h
  obtain ⟨t, ht⟩ := eventually_atTop.mp (r.placed.and (eventually_gt_atTop 0))
  obtain ⟨s, hs⟩ := h.spec
  obtain ⟨A, hp, hL⟩ := hs.scale_exact
  obtain ⟨a, ha, N, arc, hn, he, inj, reg⟩ := Core.Emit.ArcAPI.shoot hs one_pos t
  have run {D T i} (hd : 0 < D) (g : Core.Emit.Strong _ s c.gi a i D T) :=
    Study.diagnostic ⟨hs, g, hp, hd, hL⟩ r (ht a ha).2 (fun v hv => (ht v (ha.trans hv)).1)
  obtain ⟨x, hx⟩ := run one_pos hn
  rw [inv_one, mul_one] at hx
  have each z (hz : z ∈ Ioo (-1) 2) :
      ∃ y, Diagnostic c ρ (star s) a (A ^ 2 * Real.exp z) (arc z) true y := by
    simpa only [one_mul, Real.exp_neg, inv_inv] using
      run (mul_pos one_pos (Real.exp_pos _)) (he z hz)
  have : Nonempty Carrier := ⟨x⟩
  choose! y hy using each
  have sub : span ⊆ Ioo (-1) 2 := by
    refine Icc_subset_Ioo (by norm_num) ?_
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans_lt (by norm_num)
  have zero : (0:ℝ) ∈ Ioo (-1) 2 := by constructor <;> norm_num
  let b : Beacon := ⟨fun i => if i then y 0 else x⟩
  have both i : ∃ B T, Diagnostic c ρ (star s) a B T i (b.carrier i) := by
    cases i
    · exact ⟨_, _, hx⟩
    · exact ⟨_, _, hy 0 zero⟩
  choose B T q using both
  refine ⟨b, ⟨fun i => (q i).good.emitter, fun i => (q i).plus,
    fun i => (q i).minus, fun i => (q i).good.tip⟩, fun i => (q i).good,
    star s, valid hs, y, rfl, fun z hz => (hy z (sub hz)).good,
    ⟨_, pow_pos hp _, a, hx.tracks, fun z hz => (hy z (sub hz)).tracks⟩, ?_, ?_⟩
  · intro z hz w hw e
    exact inj (sub hz) (sub hw)
      (((hy z (sub hz)).launch.symm.trans e).trans (hy w (sub hw)).launch)
  · intro z hz
    have eq : launch ∘ y =ᶠ[𝓝 z] Core.Emit.launch ∘ arc :=
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds (sub hz))).mono fun u hu => (hy u hu).launch
    exact ⟨(reg z (sub hz)).1.congr_of_eventuallyEq eq,
      eq.deriv_eq.trans_ne (reg z (sub hz)).2⟩

public theorem daylightAPI : DaylightAPI where
  daylight h := ⟨h.fast, valuable h, h.range, h.steep⟩

end

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Law.Beacon.daylightAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Beacon

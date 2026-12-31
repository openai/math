module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer.Outgoing
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Lens property of outgoing Kerr (split-optics interface)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Kerr
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Competitors

At unit mass the metric on velocities agrees with `Split.form`.
Thus no `Split.Trip` timelike competitor can beat an active endpoint.
-/

section
open Kerr.Model Split

structure UnitModel (p : V 4) (a : ℝ) (e : V 3) : Prop where
  small : ‖p‖ < 1/100
  mass : mass p = 1
  spin : spin p = a • e
  unit : rad e = 1

namespace UnitModel
variable {p : V 4} {a : ℝ} {e : V 3} (h : UnitModel p a e)
include h

lemma horizon_eq : horizon a = xPlus p := by
  rw [xPlus, rPlus, h.mass, one_pow, spinSq, h.spin, smul_dotProduct, dotProduct_smul,
    rad_eq_one.mp h.unit, smul_eq_mul, smul_eq_mul, mul_one, ← sq]
  rfl

variable {σ : Gauge}

lemma bil_form {z : V 4} (hz : x z < 2) (u : V 4) :
    bil (σ.metric p z) u u =
      form σ.G (a • e) (x z) (ang z) (u 0) (fderiv ℝ x z u) (fderiv ℝ ang z u) := by
  have hD : D p (x z) = 1 - 2 * x z + x z ^ 2 * spinSq p := by
    rw [D, h.mass, mul_one, A, add_sub_right_comm]
  rw [σ.bil_metric, gForm, P, hD, σ.x_lift _ hz, ← two_mul, ← mul_assoc 2,
    one_mul, zero_mul, zero_mul, zero_mul, add_zero]
  simp only [form, ← h.spin, δ, θ, σ.ang_lift _ hz, σ.lift_time, q, c, mul_pow]
  rw [mul_assoc (-_), ← sq]
  rfl

lemma quick_arrives [Lor.PathCalc] {d : Trip} {n z : V 3} (hq : d.Quick σ.G a e n z)
    (b : ℝ) :
    (σ.cyl p).Causal (polar b (xPlus p) n) (polar (b + d.cost) 0 z) := by
  let f t := polar (b + (d.t t - d.t 0)) (d.w t) (d.n t)
  have hu : ∀ t ∈ Icc (0:ℝ) 1, x (f t) = d.w t ∧ ang (f t) = d.n t ∧
      f t ∈ (σ.cyl p).dom := by
    intro t ht
    obtain ⟨hw, hw'⟩ := hq.slab t ht
    rw [h.horizon_eq] at hw'
    have hw' := hw'.trans_lt (Gauge.plus_lt_width h.small)
    have hw'' := hw'.trans Gauge.width_lt
    have hn := rad_eq_one.mpr (hq.unit t ht)
    have hx : x (f t) = d.w t := x_polar _ hw'' hn
    exact ⟨hx, ang_polar _ hw'' hn, mem_univ _, hx.symm ▸ ⟨hw, hw'.le⟩⟩
  refine ⟨f, Lor.CausalOn.of_hasVelWithinAt ?_, fun _ ht => (hu _ ht).2.2, ?_, ?_⟩
  · intro t ht
    obtain ⟨hx, hn, hm⟩ := hu t ht
    have g := σ.good h.small
    have hx' := g.depth_lt hm
    obtain ⟨u, hf, htime⟩ : ∃ u, HasDerivWithinAt f u (Icc 0 1) t ∧ u 0 = d.dt t :=
      ⟨_, (((hq.hasT t ht).sub_const _).const_add b).tx
        (((hq.hasW t ht).const_sub 2).smul (hq.hasN t ht)), rfl⟩
    have hd := uniqueDiffOn_Icc zero_lt_one t ht
    have hdx := hd.eq_deriv _
      ((differentiableAt_x hx').hasFDerivAt.comp_hasDerivWithinAt t hf)
      ((hq.hasW t ht).congr_of_mem (fun _ ht => (hu _ ht).1) ht)
    have hdn := hd.eq_deriv _
      ((differentiableAt_ang hx').hasFDerivAt.comp_hasDerivWithinAt t hf)
      ((hq.hasN t ht).congr_of_mem (fun _ ht => (hu _ ht).2.1) ht)
    refine ⟨u, hasVelWithinAt_flat_iff.mpr hf, (g.sliced hm).causal_iff.mpr
      ⟨?_, htime.symm ▸ (hq.forward t ht).le⟩⟩
    change bil (σ.metric p (f t)) _ _ ≤ 0
    rw [h.bil_form hx', htime, hdx, hdn, hx, hn]
    exact (hq.timed t ht).le
  · dsimp only [f]; rw [sub_self, add_zero, hq.sourceW, h.horizon_eq, hq.sourceN]
  · dsimp only [f]; rw [hq.targetW, hq.targetN]; rfl

lemma cost_le [Lor.PathCalc] [Cyl.API] {P Q : V 4}
    (hp : x P = xPlus p) (hf : (σ.cyl p).Front {P} Q)
    {d : Trip} (hq : d.Quick σ.G a e (ang P) (ang Q)) :
    Q 0 - P 0 ≤ d.cost := by
  have g := σ.good h.small
  have hpos := xPlus_pos h.small
  have hs : (σ.cyl p).Source {P} := .singleton
    ⟨mem_univ _, hp.symm ▸ ⟨hpos.le, (Gauge.plus_lt_width h.small).le⟩⟩ (hp.symm ▸ hpos)
  have hn := rad_ang (g.depth_lt hf.mem)
  have he := g.front_face (s := P 0) (t := Q 0) hs (mem_univ _) hn
  rw [σ.face h.small _ _ hn, ← hf.x_eq, polar_repr] at he
  have hc := h.quick_arrives hq (P 0)
  rw [← hp, polar_repr, ← σ.face h.small (P 0) _ hn] at hc
  rw [← (he.mp hf).2]
  exact sub_le_iff_le_add'.mpr
    ((g.future_face hs (mem_univ _) hn).mp ⟨_, rfl, hc⟩).2

end UnitModel
end

/-!
## Uniform speed and acceleration in the outgoing chart

Reduce to a smooth phase field on purely spatial phase space
(with parameter included). Estimate the observable of radial and
angular velocity and its derivative along that field on compact
normalized states. Rescale momentum along any ray to apply the
estimate at any desired time.
-/

def rates (c : Cyl) (r : Ray) (t : ℝ) : ℝ × V 3 :=
  (fderiv ℝ x (r.pos t) (c.vel r t), fderiv ℝ ang (r.pos t) (c.vel r t))

structure Bounds (c : Cyl) (r : Ray) (C : ℝ) : Prop where
  speed {t} : t ∈ Icc r.a r.b → ‖rates c r t‖ ≤ C
  accel {t u} : t ∈ Icc r.a r.b → u ∈ Icc r.a r.b →
    ‖rates c r t - rates c r u‖ ≤ C * |t - u|
  continuous : ContinuousOn (rates c r) (Icc r.a r.b)

namespace Gauge
open SmoothBranching.Bichar

abbrev State := V 4 × Phase
abbrev z (s : State) := tx 0 s.2.1

def positions := {y : V 3 | x (tx 0 y) ∈ Icc 0 width}
def params := Metric.closedBall (0 : V 4) (1/200)
def states : Set State := params ×ˢ positions ×ˢ Metric.sphere 0 1

lemma small {p : V 4} (hp : p ∈ params) : ‖p‖ < 1/100 :=
  (dist_zero_right p).symm.trans_lt
    ((Metric.mem_closedBall.mp hp).trans_lt (by norm_num))

lemma compact_states : IsCompact states := by
  have h := isClosed_Icc (a := 0) (b := width) |>.preimage
    (continuous_x.comp ((continuous_const (y := (0 : ℝ))).tx continuous_id))
  have hc : IsCompact positions :=
    (isCompact_rad_le 2).of_isClosed_subset h fun y hy => by
      have : 0 ≤ x (tx 0 y) := hy.1
      exact sub_nonneg.mp (x_tx 0 y ▸ this)
  exact (isCompact_closedBall ..).prod (hc.prod (isCompact_sphere ..))

variable (σ : Gauge)

def rhs (s : State) : State := (0, field (σ.metric s.1) (0, s.2))

def obs (s : State) : ℝ × V 3 :=
  let v := tx 1 (σ.rhs s).2.1
  (fderiv ℝ x (z s) v, fderiv ℝ ang (z s) v)

def acc (s : State) : ℝ × V 3 :=
  fderiv ℝ σ.obs s (σ.rhs s)

section
variable {s : State} (hs : s ∈ states)
include hs

lemma cd_rhs : ContDiffAt ℝ 1 σ.rhs s := by
  have hn : s.2.2 ≠ 0 := fun h => by
    have : dist s.2.2 0 = 1 := hs.2.2
    rw [h, dist_self] at this
    exact zero_ne_one this
  have hb := band_of_mem hs.2.1
  have hf := (tends_field_param (n := 1) (G := σ.metric) (Gi := fun _ => σ.metric)
    (l := pure ()) (e := s.2)
    ((σ.cd_metric_joint s.1 hb).of_le (by decide)).tendsCAt
    (σ.sliced (small hs.1) hb) hn).contDiffAt
  exact contDiffAt_const.prodMk (hf.comp s
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)))

lemma cd_obs : ContDiffAt ℝ 1 σ.obs s := by
  have hz := Model.band_lt (band_of_mem hs.2.1)
  have h : ContDiffAt ℝ 1 z s := contDiffAt_const.tx contDiffAt_snd.fst
  have hv := (contDiffAt_const (c := (1 : ℝ))).tx (σ.cd_rhs hs).snd.fst
  exact ((((contDiffAt_x hz).fderiv_right le_rfl).comp s h).clm_apply hv).prodMk
    ((((contDiffAt_ang hz).fderiv_right le_rfl).comp s h).clm_apply hv)

lemma cont_acc : ContinuousAt σ.acc s :=
  (((σ.cd_obs hs).fderiv_right (m := 0) (by decide)).continuousAt).clm_apply
    (σ.cd_rhs hs).continuousAt

end

lemma field_time (p : V 4) (e : Phase) (t : ℝ) :
    field (σ.metric p) (0, e) = field (σ.metric p) (t, e) := by
  have h : shift t (σ.metric p) = σ.metric p := by
    funext z
    apply σ.metric_stationary
    rw [sp_add, sp_tx, add_zero]
  have := field_shift t (σ.metric p) 0 e
  rwa [h, zero_add] at this

lemma rates_obs (p : V 4) (r : Ray) :
    rates (σ.cyl p) r = σ.obs ∘ (fun t => (p, r.f t)) := by
  funext t
  have h : sp (r.pos t) = sp (z (p, r.f t)) := (r.sp_pos t).trans (sp_tx ..).symm
  rw [rates, Model.fderiv_eq_of_sp_eq Model.x_eq h, Model.fderiv_eq_of_sp_eq Model.ang_eq h]
  dsimp only [Function.comp_apply, obs, rhs]
  rw [σ.field_time p _ t]
  rfl

lemma rates_deriv {p : V 4} {r : Ray} (h : (σ.cyl p).IsRay r)
    {t : ℝ} (ht : t ∈ Icc r.a r.b) (hs : (p, r.f t) ∈ states) :
    HasDerivWithinAt (rates (σ.cyl p) r) (σ.acc (p, r.f t)) (Icc r.a r.b) t := by
  rw [rates_obs, acc]
  apply ((σ.cd_obs hs).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt
  rw [rhs, σ.field_time p _ t]
  exact (hasDerivWithinAt_const ..).prodMk (h.deriv t ht)

lemma rates_scale (c : Cyl) (r : Ray) {s : ℝ} (hs : 0 < s) :
    rates c (r.scale s) = rates c r := by
  funext t
  rw [rates, Cyl.vel, Ray.scale_pos, Ray.scale_mom, tang_smul _ _ hs]
  rfl

variable [Cyl.API]

lemma bounds {C : ℝ} (hb : ∀ s ∈ states, ‖σ.obs s‖ ≤ C ∧ ‖σ.acc s‖ ≤ C)
    {p : V 4} (hp : p ∈ params) {r : Ray} (h : (σ.cyl p).IsRay r) :
    Bounds (σ.cyl p) r C := by
  let k (t : ℝ) := ‖r.mom t‖⁻¹
  let s (t : ℝ) : State := (p, (r.scale (k t)).f t)
  have hr : ∀ t ∈ Icc r.a r.b, ‖rates (σ.cyl p) r t‖ ≤ C ∧ ‖σ.acc (s t)‖ ≤ C ∧
      HasDerivWithinAt (rates (σ.cyl p) r) (σ.acc (s t)) (Icc r.a r.b) t := by
    intro t ht
    have hn := norm_pos_iff.mpr (h.mom_ne t ht)
    have hk : 0 < k t := inv_pos.mpr hn
    have hs : s t ∈ states := by
      refine ⟨hp, ?_, ?_⟩
      · change x (tx 0 (r.f t).1) ∈ Icc 0 width
        rw [x_tx, ← x_tx t]
        exact (h.maps ht).2
      · change dist (k t • r.mom t) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hk.le]
        exact inv_mul_cancel₀ hn.ne'
    rw [← rates_scale _ _ hk]
    refine ⟨?_, (hb _ hs).2, σ.rates_deriv (h.scale (σ.good (small hp)) hk) ht hs⟩
    rw [rates_obs]
    exact (hb _ hs).1
  refine ⟨fun ht => (hr _ ht).1, fun ht hu => ?_, fun _ ht => (hr _ ht).2.2.continuousWithinAt⟩
  exact (convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => σ.acc (s t)) (fun _ h => (hr _ h).2.2) (fun _ h => (hr _ h).2.1) hu ht

lemma uniform :
    ∃ C, ∀ᶠ p in 𝓝 (0 : V 4), ∀ r, (σ.cyl p).IsRay r → Bounds (σ.cyl p) r C := by
  have hc : ContinuousOn (fun s => (σ.obs s, σ.acc s)) states :=
    fun _ hs => ((σ.cd_obs hs).continuousAt.prodMk (σ.cont_acc hs)).continuousWithinAt
  obtain ⟨C, hC⟩ := compact_states.exists_bound_of_continuousOn hc
  refine ⟨C, mem_of_superset (Metric.closedBall_mem_nhds _ (show (0:ℝ) < 1/200 by norm_num)) ?_⟩
  exact fun _ hp _ => σ.bounds (fun _ h => max_le_iff.mp (hC _ h)) hp

end Gauge

/-!
## Winning rays give winning trips

Reparameterize and test the slab and cost conditions of the splitting
lemma. The ray stays in the radial slab since an interior maximum further
inside than the horizon would violate causality.
-/

namespace UnitModel
open scoped SmoothBranching.RealArith

open Kerr.Model Split

variable {σ : Gauge} {p : V 4}

lemma slab [Cyl.API] (hp : ‖p‖ < 1/100) {r : Ray} (h : (σ.cyl p).Ends r)
    (hx : x r.src = xPlus p) :
    ∀ t ∈ Icc r.a r.b, x (r.pos t) ∈ Icc 0 (xPlus p) := by
  have g := σ.good hp
  have hd : ∀ t ∈ Icc r.a r.b,
      HasDerivWithinAt (x ∘ r.pos) (fderiv ℝ x (r.pos t) ((σ.cyl p).vel r t))
        (Icc r.a r.b) t :=
    fun t ht => (differentiableAt_x (g.depth_lt (h.maps ht))).hasFDerivAt.comp_hasDerivWithinAt
      _ (h.toIsRay.deriv_pos ht)
  have hc : ContinuousOn (x ∘ r.pos) (Icc r.a r.b) := fun t ht => (hd t ht).continuousWithinAt
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_, h.toIsRay.left⟩ hc
  intro s hs
  refine ⟨(h.maps hs).2.1, (hm hs).trans ?_⟩
  change x (r.pos t) ≤ _
  rcases ht.1.eq_or_lt with rfl|hl
  · exact hx.le
  rcases ht.2.eq_or_lt with rfl|hu
  · exact h.dst.le.trans (xPlus_pos hp).le
  have hn := Icc_mem_nhds hl hu
  have hzero := (hm.isLocalMax hn).hasDerivAt_eq_zero ((hd t ht).hasDerivAt hn)
  by_contra! hx
  exact (σ.inward hp (Gauge.band_of_mem (h.maps ht).2)
    (P_neg_inner hp (g.depth_lt (h.maps ht)) hx) (h.toIsRay.vel_null g ht).le
    (show (0:ℝ) < 1 from zero_lt_one)).ne hzero

abbrev span (r : Ray) := r.b - r.a

def time (r : Ray) (s : ℝ) := r.a + span r * s

lemma time_zero (r : Ray) : time r 0 = r.a := by rw [time, mul_zero, add_zero]
lemma time_one (r : Ray) : time r 1 = r.b := by rw [time, mul_one, span, add_sub_cancel]

abbrev spanDom := Icc (0:ℝ) 1

def scaled (c : Cyl) (r : Ray) (s : ℝ) := span r • rates c r (time r s)

def trip (c : Cyl) (r : Ray) : Trip where
  t := time r
  w := x ∘ r.pos ∘ time r
  n := ang ∘ r.pos ∘ time r
  dt := fun _ => span r
  dw := fun s => (scaled c r s).1
  dn := fun s => (scaled c r s).2

lemma cost_trip (c : Cyl) (r : Ray) : (trip c r).cost = span r :=
  congrArg₂ _ (time_one r) (time_zero r)

lemma sum_le (v : ℝ × V 3) : |v.1| + ‖v.2‖ ≤ 2 * ‖v‖ :=
  (add_le_add (norm_fst_le v) (norm_snd_le v)).trans (two_mul _).symm.le

lemma d_time (r : Ray) (s : ℝ) : HasDerivWithinAt (time r) (span r) spanDom s := by
  simpa only [mul_one] using! (((hasDerivWithinAt_id s spanDom).const_mul (span r)).const_add r.a)

lemma maps_time {r : Ray} (h : 0 < span r) : MapsTo (time r) spanDom (Icc r.a r.b) := by
  have hm : Monotone (time r) :=
    monotone_const.add (monotone_id.const_mul h.le)
  exact fun _ hs => ⟨(time_zero r).symm.le.trans (hm hs.1), (hm hs.2).trans (time_one r).le⟩

variable [Cyl.API] {r : Ray} {a C : ℝ} {e : V 3} (h : UnitModel p a e)
include h

local notation "cy" => σ.cyl p
local notation "trip₀" => trip cy r

lemma good_trip (hr : (cy).Ends r) (hx : x r.src = xPlus p) (hb : Bounds cy r C) :
    (trip₀).Good a (ang r.src) (ang r.dst) := by
  have hl : 0 < span r := sub_pos.mpr hr.lt
  have hm := maps_time hl
  have hz s (hs : s ∈ spanDom) := (σ.good h.small).depth_lt (hr.maps (hm hs))
  have hc : ContinuousOn (scaled cy r) spanDom :=
    (continuousOn_const (c := span r)).smul
      (hb.continuous.comp (fun s _ => (d_time r s).continuousWithinAt) hm)
  refine ⟨fun s _ => d_time r s, fun s hs => ?_, fun s hs => ?_, continuousOn_const,
    hc.fst, hc.snd, fun _ _ => hl, fun s hs => ?_, fun s hs => ang_dot (hz s hs),
    ?_, ?_, ?_, ?_⟩
  · exact ((differentiableAt_x (hz s hs)).hasFDerivAt.comp_hasDerivWithinAt _
      (hr.toIsRay.deriv_pos (hm hs))).scomp _ (d_time r s) hm
  · exact ((differentiableAt_ang (hz s hs)).hasFDerivAt.comp_hasDerivWithinAt _
      (hr.toIsRay.deriv_pos (hm hs))).scomp _ (d_time r s) hm
  · rw [h.horizon_eq]
    exact slab h.small hr hx _ (hm hs)
  · exact (congrArg (x ∘ r.pos) (time_zero _)).trans (hx.trans h.horizon_eq.symm)
  · exact (congrArg (x ∘ r.pos) (time_one _)).trans hr.dst
  · exact congrArg (ang ∘ r.pos) (time_zero _)
  · exact congrArg (ang ∘ r.pos) (time_one _)

lemma wins_trip [Lor.PathCalc] (hw : (cy).Winner {r.src} r)
    (hx : x r.src = xPlus p) (hb : Bounds cy r C) :
    (trip₀).Wins σ.G (2*C) a e (ang r.src) (ang r.dst) := by
  have hl : 0 < span r := sub_pos.mpr hw.lt
  have hm := maps_time hl
  have g := σ.good h.small
  refine ⟨h.good_trip hw.toEnds hx hb, fun s hs => ?_, fun _ _ => (cost_trip ..).symm,
    fun s hs => ?_, fun s hs t ht => ?_, fun d hd => ?_⟩
  · let v := (cy).vel r (time r s)
    have he : bil (σ.metric p (r.pos (time r s))) v v = 0 := hw.toIsRay.vel_null g (hm hs)
    have he' : bil (σ.metric p (r.pos (time r s))) (span r • v) (span r • v) = 0 := by
      rw [bil_smul_smul, he, mul_zero]
    rw [h.bil_form (g.depth_lt (hw.maps (hm hs))), map_smul, map_smul,
      Pi.smul_apply, show v 0 = 1 from rfl, smul_eq_mul, mul_one] at he'
    exact he'.le
  · rw [cost_trip]
    refine (sum_le (scaled cy r s)).trans ?_
    rw [scaled, norm_smul, Real.norm_of_nonneg hl.le, mul_comm (span r), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by gcongr; exact hb.speed (hm hs)) hl.le
  · rw [cost_trip]
    refine (sum_le (scaled cy r s - scaled cy r t)).trans ?_
    rw [scaled, scaled, ← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]
    have ha := hb.accel (hm hs) (hm ht)
    have eq : time r s - time r t = span r * (s - t) := by
      rw [time, time, add_sub_add_left_eq_sub, mul_sub]
    rw [eq, abs_mul, abs_of_pos hl] at ha
    rarith [hl * ha]
  · rw [cost_trip]
    exact h.cost_le hx (hw.front g) hd

lemma mark_trip (hw : (cy).Ends r) :
    (trip₀).mark e = mark e r.dst ((cy).endCov r) := by
  have hl : 0 < span r := sub_pos.mpr hw.lt
  dsimp only [Trip.mark, trip, scaled, rates, Function.comp_apply]
  rw [time_one, hw.endCov_vel (σ.good h.small), ← terminal, mark_terminal,
    Prod.smul_snd, Prod.smul_fst, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_neg, mul_div_mul_left _ _ hl.ne']
  have he : (cy).gen r.dst = tx 1 0 := σ.gen h.small hw.dst
  have hz := hw.dst.trans_lt zero_lt_two
  rw [he, show (cy).g = σ.metric p from rfl, σ.bil_time hw.dst, σ.bil_scri p hw.dst,
    axis_time, dx_axis _ hz, dn_axis _ hz]
  simp only [zero_mul, mul_zero, zero_add]
  rfl

/-- An active endpoint from the past horizon gives a winning trip
with the same axial mark. -/
lemma wins [Lor.PathCalc] {P Q k : V 4}
    (hb : ∀ r', (cy).IsRay r' → Bounds cy r' C)
    (hx : x P = xPlus p) (ha : (cy).Active {P} Q k) :
    ∃ d : Trip, d.Wins σ.G (2*C) a e (ang P) (ang Q) ∧ d.mark e = mark e Q k := by
  obtain ⟨r', hw, rfl, rfl⟩ := ha
  obtain rfl : r'.src = P := hw.src
  exact ⟨_, h.wins_trip hw hx (hb _ hw.toIsRay), h.mark_trip hw.toEnds⟩

end UnitModel

/-!
## The lens property follows from antipodal splitting
-/

open Kerr.Model

public theorem lens [Lor.PathCalc] [Cyl.API] [Split.Law] :
    ∃ σ : Gauge, ∀ᶠ p in 𝓝 (0 : V 4), mass p = 1 → spin p ≠ 0 →
      σ.Lens p (dir (spin p)) := by
  obtain ⟨G, hG, h0, h⟩ := Split.Law.result
  let σ : Gauge := ⟨G, hG, h0⟩
  obtain ⟨C, hC⟩ := σ.uniform
  obtain ⟨b, hb, hs⟩ := h (2*C)
  have hr := (continuous_rad.comp contDiff_spin.continuous).tendsto 0
  rw [Function.comp_apply, spin_zero, rad_zero] at hr
  refine ⟨σ, ?_⟩
  filter_upwards [hC, hr.eventually (gt_mem_nhds hb),
    (continuous_norm.tendsto (0 : V 4)).eventually (gt_mem_nhds zero_small)]
    with p hC hr hp hm ha P hx hlat
  have hu : UnitModel p (rad (spin p)) (dir (spin p)) :=
    ⟨hp, hm, (rad_smul_dir _).symm, rad_dir ha⟩
  have hx' := hx.trans_lt (band_lt (xPlus_mem hp))
  obtain ⟨z, hc, hz, hpol⟩ := hs _ ⟨rad_pos_iff.mpr ha, hr⟩ _ _
    (rad_eq_one.mp hu.unit) (ang_dot hx') hlat
  refine ⟨z, hc, fun s => rad_eq_one.mpr (hz s), fun s hs Q k he hk => ?_⟩
  obtain ⟨d, hd, he'⟩ := hu.wins hC hx hk
  rw [he] at hd
  obtain ⟨-, hmagnitude, hleft, hright⟩ := hpol _ hs d hd
  rw [← he']
  exact ⟨abs_pos.mp (zero_lt_two.trans hmagnitude),
    fun e => zero_lt_two.trans (hleft e), fun e => (hright e).trans (by norm_num)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Transfer

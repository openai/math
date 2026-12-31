module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Game
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRMonoDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBounded
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPiece
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriod

/-!
# Exterior base transport in the enlarged chart

On the entering annulus radius strictly decreases in a uniform tilted
clock (in the sense that radius *plus* a small multiple of time decreases
forward). Therefore long ray segments in the enlarged exterior ball stay in
the original exterior ball except for a uniformly bounded initial segment.
This lets us reach the same HF decay criterion on any enlargement.

`Basin` allows a possibly different solution in the enlarged chart:
we only require a good background it extends, and a tilted clock.
We also derive block stability and the setup `sound` for the final
correction, now on the base itself.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.Atlas

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER
open Wave hiding tube
open scoped Matrix.Norms.Elementwise

open scoped Price Source.Config

variable {c : Source.Config} {s : Station c} {r : Rim} (h : r.Atlas s)
include h

local notation "GM" => (r.metric s.toCoreModel)
local notation "CAP" => (r.par s.toBackground)
local notation "OP" => (r.law s.toBackground)

variable {R : ℝ} (hr : 0.5 ≤ R) (hb : R ≤ r.B)

include hr hb in
lemma rim : E5.Rim .supp R GM := by
  intro x hx
  have hrv : 0 < rad x := hx.symm ▸ lt_of_lt_of_le (by norm_num) hr
  rw [ite_eq_right (by decide)]
  refine ⟨(rad_cAt hrv).neg, ?_⟩
  convert h.g_radial (show x ∈ r.backSet from ⟨le_trans hx.le hb, le_trans hr hx.ge⟩) using 1
  · rfl
  funext i
  exact pd_neg (f := rad) (x := x) i

include hr in
lemma channels : ∃ d > 0, (CAP).Channels ⊤ (interior (E5.box R 0 s.L)) d := by
  obtain ⟨d, hd, hc⟩ := h.cap.channels
  refine ⟨d, hd, hc.enlarge (fun x hx => mem_interior_iff_mem_nhds.mpr ?_)⟩
  have hx' : rad x < R := (h.small_gap hx.2).trans (lt_of_lt_of_le (by norm_num) hr)
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx'),
    (continuous_apply 0).continuousAt.eventually (Ioo_mem_nhds hx.1.1 hx.1.2)] with y hy hy'
  exact ⟨Ioo_subset_Icc_self hy', hy.le⟩

include hr hb in
public lemma cycle [c.Ready] {k : ℕ∞} (hk : k ≤ Aug.mid c) :
    E5.Cycle k .supp R 0 s.L CAP GM := by
  have hs : tube R ⊆ tube r.B := fun _ hx => le_trans hx hb
  exact
    { radius := ⟨lt_of_lt_of_le (by norm_num) hr,
        (hb.trans_lt h.hi).trans ((show (1.26:ℝ)<2 by norm_num).trans_le Real.two_le_pi)⟩
      period := h.pos
      rim := h.rim hr hb
      periodic := h.settingsPer
      ends := by intro v hv; rw [h.cap.scale] at hv; cases hv
      cap := fun _ => ⟨h.cap.gauge, h.cap.constraint, h.cap.scale⟩
      channels := h.channels hr
      base := (h.settingsReg.mono hs).lower le_top
      periodic_g := h.g_per
      field := fun _ hx => (h.g_reg _ (hs hx)).lower hk
      temporal := fun _ hx => h.g_temporal (hs hx)
      solves := fun _ hx => h.g_solves _ (hs hx) }

/-- Basin of attraction to an old-radius ball with good background. -/
public structure Basin (r : Rim) (s : Station c) (R : ℝ) (G : TenF)
    (b : Background) : Prop where
  atlas : r.Atlas s
  size : 1 ≤ R
  cycle : E5.Cycle 300 .supp R 0 s.L (r.par s.toBackground) G
  tilted : ∃ q > 0, ∀ x ∈ ann 0.5 R, ClockAt (tensor G x) (test q) x
  anchor : b.Good c
  period : b.L = s.L
  par : b.par = s.par
  field : EqOn G (b.g .outer) (tube 1)
  reg : COn 2 (b.g .outer) (tube 1)

namespace Basin
open VacuumCollapse.Extensions

omit h

variable {G : TenF} {b : Background} (a₀ : Basin r s R G b)
include a₀

local notation "L" => (Frozen.eWave (Law.freeze OP G) G)

lemma wave_reg : COn 100 L (tube R) :=
  (a₀.cycle.piece.e (l := 100) (by norm_num)).reg

lemma prin_good {x} (hx : x ∈ tube R) : ((L).prin x).Good :=
  (a₀.cycle.temporal _ hx).wpOf_good

/-- Within radius 1, have the usual decay rate. -/
lemma inside [c.Ready] {j : ℝ} (hj : 1 ≤ j) (hj' : j ≤ 2*c.r) : UpperRate L j (-0.95) := by
  let L' := (b.frozen .outer).eWave (b.g .outer)
  have he : EqOn L L' (tube 1) := by
    intro x hx
    have hl : b.law .outer = s.law .outer := by
      unfold Background.law; rw [a₀.period, a₀.par]
    unfold L' Background.frozen
    rw [hl]
    exact congrArg Inp.eCoeff (a₀.atlas.input_old
      (fun _ hy => (a₀.cycle.field _ (le_trans hy a₀.size)).lower (by norm_num)) a₀.reg a₀.field hx)
  have hl : (L).OpticLike L' := by
    refine ⟨fun _ hx => (a₀.wave_reg _ (le_trans hx a₀.size)).lower (by decide),
      fun _ hx => congrArg Prod.fst (he hx), fun x hx => ?_⟩
    rw [he hx]
  exact a₀.anchor.blue.reduced hl (lt_of_lt_of_le (by norm_num) hj) hj'

open Ray (Phase event)

lemma track {u₀ t : ℝ} (ht : u₀ ≤ t) {e : Bool} {z : Phase 3}
    (hst : RayStays (L).prin (ball R) u₀ t e z) :
    Track L e u₀ t z := by
  have hf u (hu : u ∈ uIcc u₀ t) : event u (traj (L).prin e u₀ u z) ∈ tube R :=
    tube_mem_cons.mpr (hst.2.2 u (by rwa [uIcc_of_le ht] at hu))
  exact Track.of_flows hst.2.1 (fun _ hu => (a₀.wave_reg _ (hf _ hu)).lower (by decide))
    (fun _ hu => a₀.prin_good (hf _ hu))

/-- After time `R/q` the ray must be in the old ball. -/
lemma enters {q : ℝ} (hq : 0 < q)
    (hc : ∀ x ∈ ann 0.5 R, ClockAt (tensor G x) (test q) x)
    {u₀ t : ℝ} (ht : R / q ≤ t-u₀) {e : Bool} {z : Phase 3}
    (hst : RayStays (L).prin (ball R) u₀ t e z) :
    (traj (L).prin e u₀ t z).1 ∈ ball 1 := by
  let f u := event u (traj (L).prin e u₀ u z)
  change len _ ≤ 1
  rw [← rad_cons t]
  change rad (f t) ≤ 1
  have hp : u₀ ≤ t := sub_nonneg.mp (le_trans (div_nonneg (le_trans zero_le_one a₀.size) hq.le) ht)
  have hf u (hu : u ∈ Icc u₀ t) : f u ∈ tube R :=
    tube_mem_cons.mpr (hst.2.2 u hu)
  have hd u (hu : u ∈ Icc u₀ t) :=
    ((a₀.track hp hst).mono (by rwa [uIcc_of_le hp] : u ∈ uIcc u₀ t)).deriv_event
  have cf : ContinuousOn f (Icc u₀ t) := fun u hu =>
    ((hd u hu).choose_spec.1).continuousAt.continuousWithinAt
  by_contra! hrt
  have ctest : Continuous (test q) := by unfold test; fun_prop
  -- Minimize the test clock. This occurs at large radius and not at the start.
  obtain ⟨u, hu, min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hp)
    (ctest.comp_continuousOn cf)
  have hm : -rad (f u) - q*u ≤ -rad (f t) - q*t := min (right_mem_Icc.mpr hp)
  have hur : 0.5 ≤ rad (f u) := by
    price only [hm, hrt, mul_le_mul_of_nonneg_left hu.2 hq.le]
  have hlo : u₀ < u := by
    apply hu.1.lt_of_ne
    intro e; subst u
    price only [hm, hrt, (div_le_iff₀ hq).mp ht, show rad (f u₀) ≤ R from hf _ hu]
  -- At that point the clock has positive derivative along the ray: impossible.
  obtain ⟨v, hv, hvl⟩ := hd u hu
  have hm := a₀.cycle.temporal _ (hf _ hu)
  obtain ⟨hs, hclock⟩ := hc _ ⟨hur, hf _ hu⟩
  have pos : 0 < fderiv ℝ (test q) (f u) v := by
    have hpos := hm.isTime_iff.mp hclock v (hm.wpOf_future.mp hvl.future) hvl.ne
    rw [dotProduct_comm] at hpos
    rw [fderiv_eq_sum]
    exact hpos
  have hd' := hs.diff1.hasFDerivAt.comp_hasDerivAt u hv
  have hn := min.isLocalMinOn.hasFDerivWithinAt_nonneg hd'.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc _ _).segment_subset hu (left_mem_Icc.mpr hp)))
  exact (mul_neg_of_neg_of_pos (sub_neg.mpr hlo) pos).not_ge hn

lemma per : Periodic L s.L := by
  simpa using (a₀.cycle.piece.e (l := 100) (by norm_num)).periodic

/-- Uniform bound on segments of bounded duration, by periodic compactness. -/
lemma bounded (d j : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ e u t, u ≤ t → t ≤ u+d → ∀ z, RayStays (L).prin (ball R) u t e z →
      ‖weightedTransport L e j u t z‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := weight_bounded_periodic (ball_compact R)
    (fun _ hx => (a₀.wave_reg _ hx).lower (by decide)) (fun _ hx => a₀.prin_good hx)
    a₀.atlas.pos a₀.per j d
  refine ⟨C, hC, fun e u t hu hd z hs => hb (a₀.track hu hs) ?_ hu hd⟩
  rw [uIcc_of_le hu]
  exact hs.2.2

variable [c.Ready]

/-- Exponential decay in the enlarged ball: split off an initial bounded segment. -/
lemma sharp {j : ℝ} (hj : 1 ≤ j) (hj' : j ≤ 2*c.r) :
    ∃ D, ∀ u t, u ≤ t → ∀ e z, RayStays (L).prin (ball R) u t e z →
      ‖weightedTransport L e j u t z‖ ≤ D * Real.exp (-0.9*(t-u)) := by
  obtain ⟨q, hq, hc⟩ := a₀.tilted
  obtain ⟨d, hd, B, hB, hb⟩ := a₀.inside hj hj'
  let l := R/q
  have hl : 0 ≤ l := div_nonneg (le_trans zero_le_one a₀.size) hq.le
  obtain ⟨C, hC, hc'⟩ := a₀.bounded l j
  obtain ⟨N, mul⟩ : ∃ N : ℝ, ∀ {x y : Matrix IdS IdS ℝ} {M M' : ℝ}, ‖x‖ ≤ M → ‖y‖ ≤ M' →
      ‖x * y‖ ≤ N*M*M' := ⟨_, fun h h' => Matrix.mulRealCLM.le_of_opNorm₂_le_of_le le_rfl h h'⟩
  let D := max C (N * B * C)
  refine ⟨D * Real.exp (0.9*l), fun u t hp e z hs => ?_⟩
  let a := u+l
  rw [mul_assoc, ← Real.exp_add, show 0.9*l + -0.9*(t-u) = -0.9*(t-a) by unfold a; ring]
  obtain ht | ht := le_total t a
  · refine (hc' _ _ _ hp ht z hs).trans ?_
    apply (show C ≤ D from le_max_left ..).trans
    refine le_mul_of_one_le_right (le_max_of_le_left hC) (Real.one_le_exp ?_)
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (sub_nonpos.mpr ht)
  -- Split at a; the launched ray on [a,t] stays in the old ball.
  have ha : u ≤ a := le_add_of_nonneg_right hl
  have ht0 := a₀.track hp hs
  have sub v (hv : v ∈ Icc u t) := ht0.mono (by rwa [uIcc_of_le hp] : v ∈ uIcc u t)
  have stays v (hv : v ∈ Icc u t) : RayStays (L).prin (ball R) u v e z :=
    ⟨hs.1, (sub v hv).flows, fun w hw => hs.2.2 w ⟨hw.1, hw.2.trans hv.2⟩⟩
  have ta := sub a ⟨ha, ht⟩
  let z' := traj (L).prin e u a z
  have stay : RayStays (L).prin (ball 1) a t e z' := by
    refine ⟨ta.end_ne, (ta.change ht0).flows, ?_⟩
    intro v hv
    have hv' : v ∈ Icc u t := ⟨ha.trans hv.1, hv.2⟩
    dsimp only [z']
    rw [ta.traj_change (sub v hv').toRayPath]
    exact a₀.enters hq hc (le_sub_iff_add_le'.mpr hv.1) (stays v hv')
  have b1 := hb _ _ _ _ ht stay
  have b2 := hc' e u a ha le_rfl z (stays a ⟨ha, ht⟩)
  rw [← ta.weight_change ht0]
  let w := Real.exp (-0.9*(t-a))
  have mono : Real.exp (d*(t-a)) ≤ w := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (hd.le.trans (by norm_num)) (sub_nonneg.mpr ht))
  calc
    _ ≤ N * (B * w) * C :=
      mul (b1.trans (mul_le_mul_of_nonneg_left mono hB.le)) b2
    _ = (N * B * C)*w := by rw [← mul_assoc, mul_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le

/-- HF decay for E5, also on smaller radii. -/
public lemma decay {R' : ℝ} (hb : R' ≤ R)
    (hc : E5.Cycle 300 .supp R' 0 s.L CAP G) {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 2*c.r) :
    E5.Decay R' 0 s.L CAP G m := by
  have hw := hc.piece.e (l := 100) (by norm_num)
  refine ⟨_, hw.reg, hw.periodic, hw.eqn, ?_⟩
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 0 + (n:ℝ) * ((0+s.L)-0)) atTop atTop := by
    simpa using (tendsto_mul_const_atTop_of_pos a₀.atlas.pos).mpr tendsto_natCast_atTop_atTop
  obtain ⟨D, hD⟩ := a₀.sharp (j := (m:ℝ)) (by exact_mod_cast hm) (by exact_mod_cast hm')
  have he : Tendsto (fun t => D*Real.exp (-0.9*(t-0))) atTop (𝓝 0) := by
    have hv : Tendsto (fun t : ℝ => -0.9*t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by norm_num)).mpr tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hv).const_mul D
  filter_upwards [ht.eventually (he.eventually (gt_mem_nhds hε)),
    ht.eventually (eventually_ge_atTop 0)] with n hn hpos
  intro e z hs
  exact (hD _ _ hpos e z ⟨hs.1, hs.2.1, fun t ht => le_trans (hs.2.2 t ht) hb⟩).trans hn.le

end Basin

/-! ## Decay and stability of base -/

variable [c.Ready]

lemma basin : Basin r s r.B GM s.toBackground where
  atlas := h
  size := h.Bgt.le
  cycle := h.cycle (le_trans (by norm_num) h.Bgt.le) le_rfl (by budget c [])
  tilted := by obtain ⟨_, hp, hc⟩ := h.tilted; exact ⟨_, hp, fun _ hx => hc _ ⟨hx.2, hx.1⟩⟩
  anchor := h.bg
  period := rfl
  par := rfl
  field := h.g_old
  reg := (h.toStationGood.mid _).lower (by budget c [])

/-- Quantitative decay, for the WKB argument at order 1. -/
public lemma sharp :
    ∃ D : ℝ, ∀ (u t : ℝ) (_ : u ≤ t) (e z),
      RayStays ((Law.freeze OP GM).eWave GM).prin (ball r.B) u t e z →
      ‖weightedTransport ((Law.freeze OP GM).eWave GM) e 1 u t z‖ ≤
        D * Real.exp (-0.9*(t-u)) := by
  exact h.basin.sharp le_rfl (by budget c [])

include hr hb in
lemma decay {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 2*c.r) :
    E5.Decay R 0 s.L CAP GM m := by
  exact h.basin.decay hb (h.cycle hr hb (by budget c [])) hm hm'

/-- Supported stability follows from HF decay and C-wave stability (`dies`). -/
public lemma stable (hr : 1 ≤ R) (hb : R < r.B)
    {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ c.r/2) :
    ((CAP).eBlock GM).Stable m .supp (ball R) 0 (0+s.L) := by
  have hr' := le_trans (show (0.5:ℝ) ≤ 1 by norm_num) hr
  let k := c.r/2 + 500
  have hw := (h.cycle hr' hb.le le_rfl).piece.e (l := k) (by unfold k; budget c [])
  have hk : 200 ≤ k := by omega
  have d1 := h.decay hr' hb.le (m := 1) le_rfl (by budget c [])
  have d10 := h.decay hr' hb.le (m := 10) (by decide) (by budget c [])
  unfold E5.Decay at d1 d10
  rw [Nat.cast_one] at d1
  rw [Nat.cast_ofNat] at d10
  refine hw.valid.stable_of_stable hk (by norm_cast) (by norm_cast; omega)
    (h.decay hr' hb.le hm (by omega)) le_rfl (by norm_cast; omega)
    ((hw.stable_iff hk d1 d10).mpr ?_)
  rw [zero_add]
  exact h.dies hr hb

/-! ## Base rig -/

public lemma sound : (r.rig s).Sound := by
  have one : 1 < r.R - r.d/8 := by price only [h.width, h.lo]
  have hd : r.R + r.d/4 ≤ r.B := by unfold B; price only [h.width]
  have hr := le_trans (show (0.5:ℝ) ≤ 1 by norm_num) h.one.le
  have hk : ((6*c.M : ℕ):ℕ∞) + 300 ≤ Aug.mid c := by budget c []
  have hs : tube (r.R+r.d/4) ⊆ tube r.B := fun _ hx => le_trans hx hd
  have small := sub_lt_self r.R (show 0 < r.d/8 from div_pos h.width (by norm_num))
  refine ⟨show 500 ≤ 6*c.M by budget c [], one, small,
    lt_add_of_pos_right _ (by have := h.width; positivity),
    hd.trans_lt (h.hi.trans (by norm_num)), h.cycle hr h.buffer.le hk, ?_, ?_,
    h.channels (R := 1) (by norm_num), fun _ hx => (h.g_reg _ (hs hx)).lower hk,
    (h.settingsReg.mono hs).lower le_top, fun _ hx => h.g_temporal (hs hx)⟩
  · intro _ hm hm'
    exact h.decay hr h.buffer.le hm (hm'.trans (show 6*c.M+1 ≤ 2*c.r by budget c []))
  · exact h.rim (R := r.R-r.d/8) (le_trans (by norm_num) one.le)
      (small.le.trans h.buffer.le)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.Atlas

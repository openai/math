module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Chip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondMount
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Catch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Panel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondMountAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSkyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Installing the nodes

* Extend local short axes to global timelike lines (one per node;
  don't need a single line containing all segments). Nearby vertices
  retain chronological relations.
* Realize kernel germs as global Chip kernels with derivative
  estimates.
* Mount the lineup as a central venue to complete the installation.

`install` is the result for any painted local plan.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false

noncomputable section

open scoped Accelerate FastAdditive
open Set Filter Topology
open Kernel Focus Cyl

variable {c : Source.Config}

@[expose] public section

/-- Convert ambient labels (job to Chip convention). -/
def addr : X 4 ≃ₗᵢ[ℝ] Label := (X.consEquiv 3).symm

@[simp] lemma addr_cons (t : ℝ) (d : D) : addr (X.cons t d) = (t, d) :=
  addr.apply_symm_apply (t, d)

def patch (j : Job c) (i : j.Id) := Veil.Labels (j.beam i).o (2 * j.w)

/-- The smooth analog kernels fit all evaluations needed. -/
structure Fit (j : Job c) (b : Chip j.root.U j.Id) : Prop extends b.Safe where
  period : b.period = j.root.L
  clock (x) : b.clock x = j.root.orbit.act x
  time (i) : b.time i = j.tv i
  aim (i) : (b.detector i).d = X.tail (j.beam i).o
  sign (i) : b.strength i < 0
  send_fit (i) (z : X 4) (hz : z ∈ patch j i) :
    b.send i (addr z) = j.root.B (.onAxis (j.beam i).a z)
  hear_fit (i) (z : X 4) (hz : z ∈ patch j i) :
    b.hear i (addr z) = j.root.C (.onAxis (j.beam i).a z)
  impulse_fit (lag i k) (z : X 4) (hz : z ∈ patch j i) (y : X 4)
      (hy : y ∈ patch j k) (ht : lag = 0 → y 0 < z 0) :
    b.impulse lag i k (addr z, addr y) =
      message j.root lag (.onAxis (j.beam i).a z) (.onAxis (j.beam k).a y)

end

/-! ### Axes -/

open MeasureTheory in
lemma clamp (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ → ℝ, (f =ᶠ[𝓝 a] id) ∧ ∀ t,
      CAt ⊤ f t ∧ f t ∈ Metric.ball a ε ∧ deriv f t ∈ Icc 0 1 ∧
      (deriv f t ≠ 0 → t ∈ Metric.ball a ε) := by
  let b : ContDiffBump a := ⟨ε/8, ε/4, by positivity, by linarith⟩
  let f t := a + ∫ u in a..t, b u
  have hd (t : ℝ) : HasDerivAt f (b t) t :=
    (intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable ..)
      b.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      b.continuous.continuousAt).const_add a
  have hr : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt, (show deriv f = b from
      funext fun t => (hd t).deriv) ▸ b.contDiff⟩
  refine ⟨f, ?_, fun t => ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds a b.rIn_pos] with t ht
    have eq : ∫ u in a..t, b u = ∫ _ in a..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => b.one_of_mem_closedBall ?_
      exact (convex_closedBall a b.rIn).ordConnected.uIcc_subset
        (Metric.mem_closedBall_self b.rIn_pos.le) ht hu
    simp [f, eq]
  · rw [(hd t).deriv]
    refine ⟨hr.contDiffAt, ?_, ⟨b.nonneg, b.le_one⟩, fun hn => ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, show f t - a = ∫ u in a..t, b u from
        add_sub_cancel_left .., intervalIntegral.abs_integral_eq_abs_integral_uIoc,
        abs_of_nonneg (setIntegral_nonneg measurableSet_uIoc fun u _ => b.nonneg)]
      have hi := b.continuous.integrable_of_hasCompactSupport (μ := volume) b.hasCompactSupport
      refine lt_of_le_of_lt ((setIntegral_le_integral hi (Eventually.of_forall fun _ =>
        b.nonneg)).trans (b.integral_le_measure_closedBall volume)) ?_
      rw [Real.volume_real_closedBall b.rOut_pos.le]
      change 2 * (ε/4) < ε
      linarith only [he]
    · have : t ∈ Function.support b := hn
      rw [b.support_eq] at this
      exact Metric.ball_subset_ball (show ε/4 ≤ ε by linarith) this

namespace Base

variable [c.Ready] {s : Station c} {R : ℝ}
variable (hs : Base s R)
include hs

/-- Extend spatial path by slowly clamping time. While the clamp has
positive speed, both times are so close that the original velocity
is still timelike; the new velocity interpolates with standing still. -/
lemma prolong {a : Axis} {r : ℝ} (ha : a.GoodAt s.glass r)
    (hx : rad (a.pos r) < R) :
    ∃ b, IsLine ⊤ s.G R b ∧ b =ᶠ[𝓝 r] a.path := by
  have m : a.pos r ∈ tube R := hx.le
  have time : Timelike (s.G .inner (a.pos r)) dtCov (X.cons 1 (deriv a.path r)) := by
    rw [← (hs.lobby.glass_germ hs.good m).eq_of_nhds,
      ha.path.self_of_nhds.deriv, ← ha.vel.deriv]
    exact ha.timelike
  have pair : ∀ᶠ z in 𝓝 (r, r),
      Timelike (s.G .inner (X.cons z.1 (a.path z.2))) dtCov (X.cons 1 (deriv a.path z.2)) := by
    have snd := continuous_snd.tendsto (r, r)
    have h : Tendsto (fun z => X.cons z.1 (a.path z.2)) (𝓝 (r, r)) (𝓝 (a.pos r)) :=
      (X.continuous_cons.tendsto _).comp
        (continuousAt_fst.prodMk_nhds (ha.path_reg.continuousAt.tendsto.comp snd))
    have d : ContinuousAt (deriv a.path) r :=
      (ha.path_reg.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    have v : Tendsto (fun z => X.cons 1 (deriv a.path z.2)) (𝓝 (r, r))
        (𝓝 (X.cons 1 (deriv a.path r))) :=
      (X.continuous_cons.tendsto _).comp
        (tendsto_const_nhds.prodMk_nhds (d.tendsto.comp snd))
    have g := (hs.continuous.continuousAt (hs.near_one m)).tendsto.comp h
    exact (g.prodMk_nhds (tendsto_const_nhds.prodMk_nhds v)).eventually time.eventually
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp (pair.and
    ((continuous_snd.tendsto (r, r)).eventually (ha.near.and
      (ha.pos_reg.continuousAt.eventually (tube_near hx)))))
  obtain ⟨f, eq, hf⟩ := clamp r he
  have good (t : ℝ) := (hε (y := (r, f t))
    (by rw [Prod.dist_eq, dist_self]; exact max_lt he (hf t).2.1)).2
  have len t : StableAttractors.len ((a.path ∘ f) t) ≤ R := by
    simpa [rad, Axis.pos] using (good t).2
  refine ⟨a.path ∘ f, ⟨fun t => (good t).1.path_reg.comp t (hf t).1, len, ?_⟩,
    eq.mono fun t ht => congrArg a.path ht⟩
  intro t
  have mem : X.cons t ((a.path ∘ f) t) ∈ tube R := by rw [tube_mem, rad_cons]; exact len t
  have v := (hs.lobby.cone.pass _ mem).time
  rw [deriv.scomp t ((good t).1.path_reg.differentiableAt (by simp))
    ((hf t).1.differentiableAt (by simp))]
  obtain ⟨-, im, hd, near⟩ := hf t
  rcases hd.1.eq_or_lt with h | h
  · rwa [← h, zero_smul]
  have w := (hε (y := (t, f t))
    (by rw [Prod.dist_eq]; exact max_lt (near h.ne') im)).1
  have g := (hs.lobby.cone.good.good .inner _ (hs.mem_one mem)).temporal
  simpa only [← X.cons_smul, mul_one, ← X.cons_add, add_sub_cancel, smul_zero, add_zero]
    using g.timelike_add (w.smul h) (v.future.smul (sub_nonneg.mpr hd.2))

variable {p q : Tap}

lemma line (hp : Placed s R p) :
    ∃ b, IsLine ⊤ s.G R b ∧ b =ᶠ[𝓝 p.time] (p.axis s).path :=
  hs.prolong (hs.axis_good hp) (by rw [hs.axis_pos hp]; exact hp.ordinary.1.rad)

lemma pos_cont (hp : Placed s R p) :
    Tendsto (p.axis s).pos (𝓝 p.time) (𝓝 p.1) :=
  hs.axis_pos hp ▸ (hs.axis_good hp).pos_reg.continuousAt.tendsto

lemma pos_placed (hp : Placed s R p) :
    ∀ᶠ u in 𝓝 p.time, Placed s R ((p.axis s).pos u, p.2) := by
  apply eventually_of_follows
  intro u hu
  exact hs.placed hp (((hs.pos_cont hp).comp hu).prodMk_nhds cv_const)
    (Ev.all hp.good)

lemma consecutive (hp : Placed s R p) (hq : Placed s R q)
    (h : p = q ∨ Comparable s p.1 q.1) :
    ∀ᶠ z in 𝓝 (p.time, q.time), z.1 < z.2 →
      Before s ((p.axis s).pos z.1) ((q.axis s).pos z.2) := by
  rcases h with rfl | h
  · obtain ⟨b, hb, he⟩ := hs.line hp
    filter_upwards [continuousAt_fst.eventually he, continuousAt_snd.eventually he]
      with z h₁ h₂ lt
    rw [Axis.pos, Axis.pos, ← h₁, ← h₂]
    exact hs.lobby.cone.ch_line (hb.one le_top) lt
  · apply eventually_of_follows
    intro z hz
    evt [hs.comparable_persist h hp.mem hq.mem
      ((hs.pos_cont hp).comp hz.fst_nhds) ((hs.pos_cont hq).comp hz.snd_nhds)] with hz
    exact hz.before

def InOrder (s : Station c) (x y : X 4) : Prop :=
  x 0 < y 0 → Before s x y

lemma ordered_echoes (hp : Placed s R p) (hq : Placed s R q)
    (h : p = q ∨ Comparable s p.1 q.1) :
    ∀ᶠ z in 𝓝 (p.time, q.time), ∀ n m,
      InOrder s (s.step n ((p.axis s).pos z.1)) (s.step m ((q.axis s).pos z.2)) := by
  filter_upwards [continuousAt_fst.eventually (hs.pos_placed hp),
    continuousAt_snd.eventually (hs.pos_placed hq), hs.consecutive hp hq h]
    with z hu hv hz n m lt
  rcases lt_trichotomy n m with e | rfl | e
  · exact hs.between hu hv e
  · exact hs.before_shift (hz ((add_lt_add_iff_right (n * s.L)).mp lt)) n
  · exact Comparable.before (.inr (hs.between hv hu e)) lt

end Base

/-! ### Central geometry for a narrow venue -/

lemma narrow (a : ℝ) {E : Type} [PseudoMetricSpace E] {x : E} {P : E → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ w in 𝓝[>] 0, ∀ y, dist y x ≤ a * w → P y := by
  obtain ⟨ε, he, hε⟩ := Metric.eventually_nhds_iff.mp h
  have lim : Tendsto (fun w => a * w) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa only [mul_zero, id_eq] using t.const_mul a
  exact (lim.eventually (gt_mem_nhds he)).mono fun _ hw _ hy => hε (hy.trans_lt hw)

/-- The center label. -/
def pin (p : Tap) : Label := (p.time, p.2.d)

lemma center_addr (p : Tap) : addr p.center = pin p := addr_cons ..

/-- Ports varying both time and angle, on a node's axis. -/
def socket (s : Station c) (p : Tap) (z : Label) : Port :=
  ((p.axis s).pos z.1, z.2)

namespace Base

variable {s : Station c} {R : ℝ}

def Small (s : Station c) (R : ℝ) (p : Tap) (T : ℝ) : Prop :=
  ∀ z ∈ Veil.diamond p.time T, (p.axis s).lab z ∈ tube R

variable [c.Ready] (hs : Base s R) {p : Tap}
include hs

lemma small_core (hp : Placed s R p) : ∀ᶠ T in 𝓝[>] 0, Small s R p T := by
  have h : ∀ᶠ z in 𝓝 (X.cons p.time 0), (p.axis s).lab z ∈ tube R := by
    apply (Axis.GoodAt.lab_reg (x := X.cons p.time 0) (hs.axis_good hp)).continuousAt
      (U := tube R)
    rw [Axis.lab_zero, hs.axis_pos hp]
    exact tube_near hp.ordinary.1.rad
  filter_upwards [narrow 1 h] with T h z hz
  exact h z (by rw [one_mul]; exact Veil.diamond_dist hz)

lemma socket_dir (hp : Placed s R p) (d : D) :
    socket s p (p.time, d) = p.atDir d :=
  Prod.ext (hs.axis_pos hp) rfl

lemma socket_pin (hp : Placed s R p) : socket s p (pin p) = p.port :=
  hs.socket_dir hp _

lemma socket_soft (hp : Placed s R p) : Soft (socket s p) (pin p) := by
  filter_upwards [(continuous_fst.tendsto (pin p)).eventually (hs.axis_good hp).near]
    with z hz
  exact (hz.pos_reg.comp _ contDiffAt_fst).prodMk contDiffAt_snd

lemma ordinary_near (hp : Placed s R p) :
    ∀ᶠ z in 𝓝 p.center, s.Ordinary R (Port.onAxis (p.axis s) z) := by
  have t := addr.continuous.tendsto p.center
  rw [center_addr] at t
  have g := (hs.socket_soft hp).cont.tendsto.comp t
  rw [hs.socket_pin hp] at g
  exact g.eventually (hs.eligible hp.ordinary)

end Base

abbrev resize (j : Job c) (w : ℝ) := {j with w}

/-- Beam sites match planned taps (centers, axes), independent
of job width. -/
structure Sites (j : Job c) (p : j.Id → Tap) : Prop where
  axis (i) : (j.beam i).a = (p i).axis j.root
  center (i) : (j.beam i).o = (p i).center

namespace Sites

variable {j : Job c} {p : j.Id → Tap} (h : Sites j p)

lemma mk' (he : ∀ i, j.nominal i = (p i).port)
    (ha : ∀ i, (j.beam i).a = (p i).axis j.root) : Sites j p :=
  ⟨ha, fun i => addr.injective (by
    rw [center_addr]
    exact Prod.ext (congrArg Port.time (he i)) (congrArg (fun z : Port => z.2) (he i)))⟩

include h

lemma change_width (w : ℝ) : Sites (resize j w) p := ⟨h.axis, h.center⟩

lemma time (i) : j.tv i = (p i).time := by rw [Job.tv, h.center]; rfl

lemma vertices {x} (hx : x ∈ j.vertices (32 * j.w)) :
    ∃ i t n, dist t (p i).time ≤ 32 * j.w ∧
      x = j.root.step n (((p i).axis j.root).pos t) := by
  obtain ⟨i, n, t, e, ht⟩ := hx
  rw [h.axis] at e
  rw [h.time] at ht
  exact ⟨i, t, n, ht, by rw [← e]; exact (j.echo_echo_neg ..).symm⟩

/-- Strengthen guarded geometry to central (`v` any guarded venue
with small enough T and small enough width). -/
lemma central [c.Ready] {R : ℝ} (hs : Base j.root R) (hp : Row j.root R p) :
    ∀ᶠ w in 𝓝[>] 0, ∀ v : (resize j w).Venue, v.Guarded →
      (∀ i, Base.Small j.root R (p i) v.T) → v.Central R := by
  choose b hb eq using fun i => hs.line (hp.placed i)
  have rel (i k) : p i = p k ∨ Comparable j.root (p i).1 (p k).1 := by
    by_cases e : i = k
    · exact .inl (congrArg _ e)
    · exact .inr (hp.distinct e)
  filter_upwards [
    eventually_all.mpr fun i => narrow 32 (hs.ordinary_near (hp.placed i)),
    eventually_all.mpr fun i => narrow 32 (eq i),
    eventually_all.mpr fun i => eventually_all.mpr fun k =>
      narrow 32 (hs.ordered_echoes (hp.placed i) (hp.placed k) (rel i k))]
    with w ordinary line order v hv ht
  have h := h.change_width w
  refine ⟨hv, hs.lobby, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨i, n, y, hy, e⟩
    rw [h.center] at hy
    rw [h.axis] at e
    have m := ht i y hy
    rw [e, tube_mem, rad, Job.echo_tail] at m
    exact m
  · intro i x hx
    rw [h.center] at hx
    rw [h.axis]
    exact ordinary i x hx.2
  · intro x hx y hy
    obtain ⟨i, t, n, ht, rfl⟩ := h.vertices hx
    obtain ⟨k, u, m, hu, rfl⟩ := h.vertices hy
    exact order i k (t, u) (by rw [Prod.dist_eq]; exact max_le ht hu) n m
  · intro i
    rw [h.axis, h.time]
    refine ⟨b i, hb i, fun t ht => line i t ?_⟩
    rwa [← Metric.mem_closedBall, Real.closedBall_eq_Icc]

end Sites

/-! ### Extending kernel germs -/

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compact cutoff, reducing global estimates to Cv tests. -/
public lemma smooth_cut {b : E → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hc : HasCompactSupport b)
    {g : Gauge} {f : ℋ (E → F)} {r : ℋ ℝ}
    (hr : Ev (COn ⊤ f (tsupport b)))
    (hs : ∀ a ∈ tsupport b, ∀ x : ℋ E, Ev (x ∈ tsupport b) → Cv x a → g.Sym ⊤ f x 1 r) :
    Smooth g (fun x => b x • f x) r := by
  have off (f : E → F) {x} (hx : x ∉ tsupport b) : (fun y => b y • f y) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hx (tsupport_smul_subset_left b f h)
  constructor
  · evt [hr]
    intro x _
    by_cases h : x ∈ tsupport b
    · exact hb.contDiffAt.smul (hr x h)
    · exact contDiffAt_const.congr_of_eventuallyEq (off f h)
  · intro x
    by_cases h : Ev (x ∈ tsupport b)
    · obtain ⟨a, ha, ca⟩ := exists_cv_mem hc h
      simpa only [one_mul] using!
        (CvJet.fixed hb.contDiffAt ca).sym.of_ordinary.smul (hs a ha x h ca)
    · apply Gauge.Sym.zero.congr
      evt [Ev.not_iff.mpr h] with hx
      exact off f hx

variable [FiniteDimensional ℝ E] {x : E}

omit [Axes E ι] in
lemma select_bump {P : E → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ b : ContDiffBump x, ∀ y ∈ tsupport b, P y := by
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨⟨r/2, r, half_pos hr, half_lt_self hr⟩, ?_⟩
  rw [ContDiffBump.tsupport_eq]
  exact fun _ hy => hr' hy

lemma Soft.extend {f : E → F} (hf : Soft f x) :
    ∃ g, g =ᶠ[𝓝 x] f ∧ Smooth ordinary g 1 := by
  obtain ⟨b, hb⟩ := select_bump hf
  refine ⟨fun y => b y • f y, ?_, smooth_cut b.contDiff b.hasCompactSupport (Ev.all hb)
    (fun _ ha _ _ ca => (CvJet.fixed (hb _ ha) ca).sym)⟩
  filter_upwards [b.eventuallyEq_one] with y hy
  rw [hy, Pi.one_apply, one_smul]

variable {a : ℝ} {f : ℕ → E → ℝ}

omit [FiniteDimensional ℝ E] in
lemma Tail.bound (h : Tail a f x) (hr : ∀ k, CAt ⊤ (f k) x)
    {y : ℋ E} (hy : Cv y x) (k : ℋ ℕ) :
    ordinary.Sym ⊤ (f k) y 1 (boost (-a) k) := by
  have s : ordinary.Sym ⊤ (fun z => boost a k * f k z) y 1 1 := by
    rcases nat_cases k with ⟨j, hj⟩ | hk
    · exact (CvJet.fixed
        ((contDiffAt_const (c := boost a j)).mul (hr j)) hy).sym.congr (by
          evt [hj]; rw [hj])
    · exact (h k y hk hy).sym
  have t := (Gauge.Sym.const (show ordinary.Dom (boost (-a) k) _ from .refl)).mul s
  simp only [mul_one] at t
  refine t.congr (Ev.all (Eventually.of_forall fun z => ?_))
  dsimp only
  rw [← mul_assoc, boost_mul, neg_add_cancel, boost_zero, one_mul]

/-- Tail estimates on germs, plus choice of a smooth lag-zero germ,
give global realizations with decay. Use common cutoff (common
neighborhood of agreement). If lag-zero germ vanishes, keep it zero. -/
lemma Trail.extend (h : Trail a f x) (h₀ : Soft (f 0) x) :
    ∃ g : ℕ → E → ℝ, (∀ᶠ y in 𝓝 x, ∀ k, g k y = f k y) ∧
      (f 0 =ᶠ[𝓝 x] 0 → g 0 = 0) ∧
      ∀ k : ℋ ℕ, Smooth ordinary (g k) (boost (-a) k) := by
  have zero : ∀ᶠ y in 𝓝 x, f 0 =ᶠ[𝓝 x] 0 → f 0 y = 0 :=
    eventually_all.mpr (fun h => h)
  obtain ⟨b, hb⟩ := select_bump (h.and (h₀.and zero))
  have hr y (hy : y ∈ tsupport b) (k) : CAt ⊤ (f k) y := by
    cases k with
    | zero => exact (hb y hy).2.1
    | succ _ => exact (hb y hy).1.2 _ (Nat.succ_pos _)
  refine ⟨fun k y => b y • f k y, ?_, ?_, ?_⟩
  · filter_upwards [b.eventuallyEq_one] with y hy k
    rw [hy, Pi.one_apply, one_smul]
  · intro hz
    funext y
    dsimp only
    by_cases hy : b y = 0
    · rw [hy, zero_smul, Pi.zero_apply]
    · rw [(hb y (subset_closure hy)).2.2 hz, smul_zero, Pi.zero_apply]
  · intro k
    exact smooth_cut b.contDiff b.hasCompactSupport (Ev.all fun y hy => hr y hy k)
      (fun z hz _ _ cy => (hb z hz).1.1.bound (hr z hz) cy k)

omit [FiniteDimensional ℝ E] in
lemma Trail.positive (h : Trail a f x) {g : ℕ → E → ℝ}
    (he : ∀ k, 0 < k → g k = f k) : Trail a g x := by
  refine h.mono fun y hy => ⟨?_, fun k hk => by rw [he k hk]; exact hy.2 k hk⟩
  intro k z hk hz
  refine (hy.1 k z hk hz).congr ?_ .rfl
  evt [hk.ev (eventually_gt_atTop 0)] with hp
  rw [he k hp]

end

/-! ### Writing local kernels -/

variable [c.Ready] {s : Station c} {R : ℝ}

namespace LocalPlan

variable {I : Type} [Fintype I] {p : I → Tap} {h : I → Patch} {g : I → ℝ}

abbrev Pair := Label × Label

def sockets (s : Station c) (p : I → Tap) (i j : I) (z : Pair) :=
  (socket s (p i) z.1, socket s (p j) z.2)

def pins (p : I → Tap) (i j : I) := (pin (p i), pin (p j))

def pair (z : Pair) := (addr.symm z.1, addr.symm z.2)

open Classical in
def kernel (s : Station c) (p : I → Tap) (h : I → Patch) (i j : I) (k : ℕ) : Pair → ℝ :=
  if k = 0 ∧ i = j then h i ∘ pair else msg s k ∘ sockets s p i j

lemma soft_pair (x : Pair) : Soft pair x :=
  Soft.always fun _ => (addr.symm.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk
    (addr.symm.contDiff.contDiffAt.comp _ contDiffAt_snd)

variable (hs : Base s R) (hp : LocalPlan s R p h g) (i j : I)

section
include hp hs

lemma sockets_pins :
    sockets s p i j (pins p i j) = ((p i).port, (p j).port) :=
  Prod.ext (hs.socket_pin (hp.row.placed i)) (hs.socket_pin (hp.row.placed j))

lemma soft_sockets : Soft (sockets s p i j) (pins p i j) :=
  Soft.pair ((Soft.always (x := pins p i j) fun _ => contDiffAt_fst).then'
      (hs.socket_soft (hp.row.placed i)))
    ((Soft.always (x := pins p i j) fun _ => contDiffAt_snd).then'
      (hs.socket_soft (hp.row.placed j)))

lemma kernel_trail {a : ℝ} (ha : Rate s R a) :
    Trail a (kernel s p h i j) (pins p i j) := by
  refine (Trail.comp (hp.soft_sockets hs i j) (f := msg s) ?_).positive ?_
  · rw [hp.sockets_pins hs]
    exact ha (hp.row.placed i) (hp.row.placed j) (hp.clean i j)
  · intro k hk
    rw [kernel, ite_eq_right]
    exact fun hz => hk.ne' hz.1

lemma kernel_soft : Soft (kernel s p h i j 0) (pins p i j) := by
  rw [kernel]
  split
  · next e =>
      obtain ⟨_, rfl⟩ := e
      exact (soft_pair _).then' ((hp.fills i).mono fun _ hy => hy.1)
  · next e =>
      apply (hp.soft_sockets hs i j).then'
      rw [hp.sockets_pins hs]
      exact hs.soft_message (hp.row.placed i) (hp.row.placed j) (hp.clean i j) _ e

lemma kernel_dead (ht : (p i).time < (p j).time) :
    kernel s p h i j 0 =ᶠ[𝓝 (pins p i j)] 0 := by
  rw [kernel, ite_eq_right]
  · have hc := (hp.soft_sockets hs i j).cont.tendsto
    rw [hp.sockets_pins hs] at hc
    filter_upwards [(continuous_swap.tendsto _ |>.comp hc).eventually
      (hs.dead (hp.row.placed j).ordinary (hp.row.placed i).ordinary ht)]
      with z hz
    exact hz
  · rintro ⟨_, rfl⟩
    exact lt_irrefl _ ht

omit hs [c.Ready] in
lemma kernel_agrees :
    ∀ᶠ z in 𝓝 (pins p i j), ∀ k : ℕ, (k = 0 → z.2.1 < z.1.1) →
      kernel s p h i j k z =
        message s k (socket s (p i) z.1) (socket s (p j) z.2) := by
  by_cases e : i = j
  · subst j
    filter_upwards [(soft_pair (pins p i i)).cont.eventually (hp.fills i)]
      with z hz k ht
    rw [kernel]
    split
    · next hk =>
        obtain ⟨rfl, _⟩ := hk
        exact hz.2 (ht rfl)
    · rfl
  · refine Eventually.of_forall fun z k ht => ?_
    rw [kernel, ite_eq_right (fun he => e he.2)]
    rfl

end

/-- Local kernels used on the chip. Retains enough germ information
for the collapsed net to be exactly the scalar panel (and for the
pilot to give the right effective strength, using the very extension
of the self-kernel that was fixed in planning). -/
structure Wired (p : I → Tap) (h : I → Patch) (g : I → ℝ) (b : Chip s.U I) : Prop where
  period : b.period = s.L
  clock : b.clock = s.orbit.act
  time (i : I) : b.time i = (p i).time
  detector (i : I) : b.detector i = (p i).2
  strength : b.strength = g
  send (i : I) : b.send i =ᶠ[𝓝 (pin (p i))] s.B ∘ socket s (p i)
  hear (i : I) : b.hear i =ᶠ[𝓝 (pin (p i))] s.C ∘ socket s (p i)
  impulse (i j : I) : ∀ᶠ z in 𝓝 (pins p i j), ∀ k, b.impulse k i j z = kernel s p h i j k z

variable {b : Chip s.U I} (hb : Wired p h g b)

section
include hb

omit [c.Ready] [Fintype I] in
lemma test {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Label → F) :
    b.test i f = (p i).2.test (fun d => f ((p i).time, d)) := by
  rw [Chip.test, hb.detector, hb.time]

include hp hs

lemma single {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Label → F} {l : Port → F}
    (he : f =ᶠ[𝓝 (pin (p i))] l ∘ socket s (p i)) : b.test i f = (p i).onPort l := by
  rw [test i hb]
  refine test_congr ?_
  have t : Tendsto (fun d => ((p i).time, d)) (𝓝 (p i).2.d) (𝓝 (pin (p i))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [t.eventually he] with d hd
  rw [hd, Function.comp_apply, hs.socket_dir (hp.row.placed i)]
  rfl

omit hs hp [c.Ready] [Fintype I] in
lemma link_kernel (k : ℕ) : b.link k i j =
    sound (p i).2 (p j).2 (fun w => kernel s p h i j k (((p i).time, w.1), ((p j).time, w.2))) := by
  simp only [Chip.link, test _ hb]
  have t : Tendsto (fun w => (((p i).time, w.1), ((p j).time, w.2)))
      (𝓝 ((p i).2.d, (p j).2.d)) (𝓝 (pins p i j)) :=
    (tendsto_const_nhds.prodMk_nhds continuousAt_fst).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds continuousAt_snd)
  change sound (p i).2 (p j).2
    (fun w => b.impulse k i j (((p i).time, w.1), ((p j).time, w.2))) = _
  apply sound_congr
  exact (t.eventually (hb.impulse i j)).mono fun _ hw => hw k

omit hs hp [c.Ready] [Fintype I] in
lemma effective : b.effective = fun i => gain (pilot (p i) (h i)) (g i) := by
  funext i
  rw [Chip.effective, hb.strength, link_kernel i i hb, kernel, ite_eq_left ⟨rfl, rfl⟩]
  rfl

lemma link_radio (k : ℕ) (hk : ¬ (k = 0 ∧ i = j)) :
    b.link k i j = radio s k (p i) (p j) := by
  rw [link_kernel i j hb, kernel, ite_eq_right hk, radio_sound]
  refine congrArg (sound _ _) (funext fun w => ?_)
  dsimp only [Function.comp_apply, sockets]
  rw [hs.socket_dir (hp.row.placed i), hs.socket_dir (hp.row.placed j)]
  rfl

lemma collapsed : b.collapsed = panel s Eq p p := by
  classical
  unfold Chip.collapsed panel
  rw [Net.mk.injEq]
  refine ⟨hb.clock, congrArg cols (funext fun i => hp.single hs i hb (hb.send i)),
    congrArg ContinuousLinearMap.pi (funext fun i => hp.single hs i hb (hb.hear i)),
    funext fun k => congrArg cols (funext fun j => funext fun i => ?_)⟩
  unfold relayed
  split
  · rfl
  · exact hp.link_radio hs i j hb k ‹_›

end

include hp hs

/-- Extend each germ to the global label space; the resulting operators
are safe since collapse is exactly our successful scalar panel. -/
theorem chip : ∃ b : Chip s.U I, Wired p h g b ∧ b.Safe := by
  have sock i := hs.socket_soft (hp.row.placed i)
  have e i : s.Ordinary R (socket s (p i) (pin (p i))) := by
    rw [hs.socket_pin (hp.row.placed i)]
    exact (hp.row.placed i).ordinary
  choose send vs rs using fun i => ((sock i).then' (hs.soft_B (e i))).extend
  choose hear vh rh using fun i => ((sock i).then' (hs.soft_C (e i))).extend
  obtain ⟨a, pos, rate⟩ := hs.rate
  choose imp vi zi ri using fun i j =>
    (hp.kernel_trail hs i j rate).extend (hp.kernel_soft hs i j)
  let b : Chip s.U I :=
    ⟨s.L, s.orbit.act, send, hear, fun k i j => imp i j k,
      fun i => (p i).time, fun i => (p i).2, g⟩
  have hb : Wired p h g b :=
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, vs, vh, vi⟩
  have pl := hp.row.placed
  refine ⟨b, hb, ?_, hs.pos, rs, rh, ⟨a, pos, fun k i j => ri i j k⟩,
    fun {i j} ht => zi i j (hp.kernel_dead hs i j ht), fun i => ⟨(pl i).pos, (pl i).lt⟩, ?_,
    fun i => (pl i).good, ?_⟩
  · exact hs.system.finite
  · intro i j e
    exact Classical.byContradiction fun h => (hp.row.distinct h).ne_time e
  · rw [hp.collapsed hs hb, effective hb]
    exact hp.success

end LocalPlan

omit [c.Ready] in
/-- If the width is small enough, the Chip will fit: kernel germs
suffice. -/
lemma Sites.fit {j : Job c} {p : j.Id → Tap} {h : j.Id → Patch} {g : j.Id → ℝ}
    (hs : Sites j p) (hp : LocalPlan j.root R p h g) {b : Chip j.root.U j.Id}
    (hb : LocalPlan.Wired p h g b) (safe : b.Safe) :
    ∀ᶠ w in 𝓝[>] 0, Fit (resize j w) b := by
  filter_upwards [
    eventually_all.mpr fun i => narrow 2 (hb.send i),
    eventually_all.mpr fun i => narrow 2 (hb.hear i),
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      narrow 2 ((hb.impulse i j).and (hp.kernel_agrees i j))]
    with w vs vh vi
  have hs := hs.change_width w
  have sock i z : Port.onAxis ((resize j w).beam i).a z = socket j.root (p i) (addr z) := by
    rw [hs.axis]
    rfl
  have near i z (hz : z ∈ patch (resize j w) i) : dist (addr z) (pin (p i)) ≤ 2 * w := by
    rw [← center_addr, addr.isometry.dist_eq, ← hs.center]
    exact hz.2
  refine ⟨safe, hb.period, fun x => ?_, fun i => (hb.time i).trans (hs.time i).symm, ?_,
    hb.strength ▸ hp.sign, ?_, ?_, ?_⟩
  · rw [hb.clock]; rfl
  · intro i
    rw [hb.detector, hs.center, Tap.center, X.tail_cons]
  · intro i z hz
    rw [sock]
    exact vs i _ (near i z hz)
  · intro i z hz
    rw [sock]
    exact vh i _ (near i z hz)
  · intro lag i k z hz y hy ht
    rw [sock, sock]
    obtain ⟨imp, agree⟩ := vi i k (addr z, addr y) (by
      rw [Prod.dist_eq]; exact max_le (near i z hz) (near k y hy))
    exact (imp lag).trans (agree lag ht)

/-! ### Mounting -/

lemma Base.box {n : ℕ} {p : Fin n → Port}
    (hs : Base s R) (hp : s.Lineup p) :
    ∃ b, s.Catch b ∧ tsupport s.profile ⊆ b ∧
      (∀ i, s.record (p i) ∈ interior b) ∧ ∃ F, s.Home F b := by
  obtain ⟨m, g, hg⟩ := hs.controlled.grid hs.good.host
  obtain ⟨B, hc, ho, hk⟩ := hg.off_box
  have h := hs.good.profile
  obtain ⟨b, bc, bo, sub, record⟩ := hp.exists_box hs.good _ (hc.union h.compact)
    (fun x hx => hx.elim (ho x) (h.offAxis x))
  have le := sub.trans interior_subset
  exact ⟨b, ⟨m, g, hg, fun z _ hx => le (.inl (hk z hx))⟩, fun _ hx => le (.inr hx),
    record, hs.good.exists_home bc bo⟩

public theorem install (hs : Base s R) {n : ℕ} {p : Fin n → Tap} {h : Fin n → Patch}
    {g : Fin n → ℝ} (hp : LocalPlan s R p h g) (hn : Paint s p) :
    ∃ (j : Job c) (v : j.Venue),
      j.root = s ∧ j.order = 1 ∧ Ground j ∧
      (∃ F, j.root.Home F j.box ∧ ∃ δ ∈ Ioo 0 F.top, j.D = F.drum F.upper δ) ∧
      v.Central R ∧ j.root.Catch j.box ∧
      ∃ b, Fit j b := by
  obtain ⟨b, hb, safe⟩ := hp.chip hs
  have defensible := hs.defensible hp.row hp.clean hn
  have hl := defensible.toLineup
  obtain ⟨box, catchB, cover, hr, F, home⟩ := hs.box hl
  have hu : F.upper ∈ Ico F.upper (2 * F.upper) :=
    ⟨le_rfl, by linarith only [home.engine.upper]⟩
  have mount := hl.mount hs.good home hr hu zero_lt_one

  -- Forge radial level; then small venue core; then narrow labels.
  obtain ⟨δ, hd, mount⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT home.engine.top)).and mount).exists
  obtain ⟨T, ht, a, ma, mount⟩ :=
    ((eventually_all.mpr fun i => hs.small_core (hp.row.placed i)).and mount).exists
  let proto := a.job s (F.drum F.upper δ) box 0 1
  have sites : Sites proto p := Sites.mk' ma.nominal ma.axis
  obtain ⟨w, central, fit, mount⟩ :=
    ((sites.central hs hp.row).and ((sites.fit hp hb safe).and mount)).exists

  let j := resize proto w
  let v : j.Venue := a.venue _ _ _ _ _ T
  have hv : v.Guarded := (mount 1).2.1 defensible
  have hg : Ground j := ⟨home.deck hs.good hu hd, ⟨v, hv.toSound⟩, cover⟩
  exact ⟨j, v, rfl, rfl, hg, ⟨F, home, δ, hd, rfl⟩,
    central v hv ht, catchB, b, fit⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

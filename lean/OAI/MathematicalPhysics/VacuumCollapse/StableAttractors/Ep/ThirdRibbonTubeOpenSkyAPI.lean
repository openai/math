module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeOpenSky
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying.Impulse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWindEpoch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSoundings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeMooringAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Descends
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSteeringAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle

-- end internal

/-!
# Calibration and Jacobi estimates

Main conclusions:

* `calibration₀`: sheet positioning, ruling velocity, waist fan (via `Watch`);
* `crossings₀`: open sky for a sharply aimed build;
* `waistRank`: the waist aiming chart has determinant bounded away from zero.

Here we supply the inputs to `Impulse` coming from the **limiting**
station and ray data:

* vertical-to-asymptotic rank at the root (`palette`);
* first variation in chart time slice, with rank at least one on vertical
  momenta for the windows used when the tube stamp has nonzero finite
  limit (`photo` and `one`);
* horizon generator and crossing tests against these variations (`outrun`).

`Scene` sets up the limiting ray using lens descent: echo i, limiting
root phase z at root time u, and limiting momentum adjustment c.
`Slide` also limits chart time, on either side j.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

open scoped Accelerate
open Set Function Filter Topology

namespace Flying
open scoped Epoch Tactic.Generic
open Ribbon Ribbon.Launch Gauge Wedge Cyl Rail ER
attribute [local instance] Wheel.sb Wheel.ready' Wheel.ladder Watch.wheel

open Kit Passage
open Ray (Phase)
open Book

lemma Watch.usually : Usually Watch := by
  generic[3] ep => exact ⟨demand% Wheel.usually, demand% moored, demand% Kit.spacing⟩

epoch_bundle Weather where
  watch := Watch.usually
  desc := Kit.descent
  wind := station_wideZoom
  weather := flatStation_winds
  room := flatStation_roomy

attribute [local instance] Weather.watch
variable [Epoch] [Weather]

/-! ## First variation of asymptotic label -/

structure Scene (l : ℋ Lens) where
  i : ℋ ℤ
  o : Leg
  z : Phase 3
  last : ℝ
  desc : Lens.Descends l i o z last
  c : ℝ
  cv : Cv (Moor.factor l) c
  ne : c ≠ 0

namespace Scene
open scoped Price

variable {l : ℋ Lens}

lemma exists_of (ok : Ev l.Ok) : Nonempty (Scene l) := by
  obtain ⟨i, o, z, t, d⟩ := Weather.desc.lens ok
  have J := Watch.moor.journey ok
  obtain ⟨c, h⟩ := J.scale.1.exists_cv
  refine ⟨i, o, z, t, d, c, h, ?_⟩
  rintro rfl
  exact cv_zero_iff.mp h (J.scale.2.mono (.all (by simp)))

variable (s : Scene l)

abbrev u := s.o.t
abbrev here : Z := (s.u, s.z)

lemma small : len s.z.1 < 1 := by
  let x := Ray.event s.u s.z
  have p : x ∈ closure design.district.region := by
    apply (isClosed_closure.preimage continuous_fst).closure_subset_iff.mpr _ s.desc.rule
    exact fun z h => subset_closure h.1
  have g := (Weather.room.wide.region x p).1.trans (by norm_num : (0.4 : ℝ) < 1)
  simpa [rad, x, Ray.event] using g

abbrev tint : Z → Phase 3 :=
  fun z => Ray.dil s.c (flatStation.wideZoom.label s.u z.1 z.2)

def swatch : Swatch := fderiv ℝ s.tint s.here

lemma state : CvJet 1 (Moor.start l (Moor.factor l)) (Moor.base l) s.tint s.here := by
  have bot : Follows (l.t + (album l).s.lo - Ep.mark s.i) atBot := by
    have a := tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_atTop.2 K.large)))
    refine (s.desc.time.add_atBot a).congr' ?_
    evt []
    exact sub_add_eq_add_sub ..
  have c := (Weather.wind s.i).tail (a := (l.t, Moor.base l))
    (cv_pair s.desc.time (cv_pair s.desc.time s.desc.z)) bot s.small s.desc.run.basin
  have h := c.right
  exact h.fst.prodMk ((CvJet.const s.cv).smul h.snd)

lemma y_d :
    HasFDerivAt (fun a : Z => yLabel flatStation.wideZoom s.u a.1 a.2)
      (markY.comp s.swatch) s.here :=
  markY.hasFDerivAt.comp (f := s.tint) s.here (s.state.reg.diff le_rfl).hasFDerivAt

lemma radial :
    s.swatch (0, 0, s.z.2) = (0, (s.tint s.here).2) := by
  have d (z : Phase 3) : HasDerivAt (Ray.dil · z) (0, z.2) 1 := by
    have h := (hasDerivAt_id' (1 : ℝ)).smul_const z.2
    rw [one_smul] at h
    exact (hasDerivAt_const _ z.1).prodMk h
  have dh : HasFDerivAt s.tint s.swatch (s.u, Ray.dil 1 s.z) := by
    simp only [Ray.dil, one_smul]
    exact (s.state.reg.diff le_rfl).hasFDerivAt
  have path := (hasDerivAt_const 1 s.u).prodMk (d s.z)
  have j := dh.comp_hasDerivAt 1 path
  apply j.unique
  refine (d (s.tint s.here)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds zero_lt_one] with r hr
  change Ray.dil _ (flatStation.wideZoom.label s.u s.u (Ray.dil r s.z)) = _
  rw [s.desc.run.basin.label_dil _ hr]
  exact Prod.ext rfl (smul_comm _ _ _)

open ContinuousLinearMap in
lemma palette : Palette l s.swatch where
  ok := s.desc.ok
  diff := s.state.uc.diff le_rfl
  launch := s.state.fderiv_cv le_rfl
  rank q y n := by
    let V : X 3 →L[ℝ] Phase 3 := s.swatch.comp ((inr ℝ _ _).comp (inr ℝ _ _))
    change markY (V q) = 0 at y
    change (V q).2 0 = 0 at n
    have v : V s.z.2 = (0, (s.tint s.here).2) := s.radial
    -- Fixed y-label: by Run's rank hypothesis q has to be radial.
    let a := s.z.2 ⬝ᵥ q
    have e : q = a • s.z.2 := by
      apply sub_eq_zero.mp
      apply s.desc.run.rank
      · have z : s.z.2 ⬝ᵥ s.z.2 = 1 := dot_of_mem_shell s.desc.unit
        rw [dotProduct_sub, dotProduct_smul, z]
        simp [a]
      · have d := s.y_d.comp s.z
          ((hasFDerivAt_const s.u s.z).prodMk (hasFDerivAt_id s.z))
        change HasFDerivAt (yLabel _ s.o.t s.o.t) _ _ at d
        rw [d.fderiv]
        change markY (V (q - a • s.z.2)) = 0
        rw [map_sub, map_smul, v, map_sub, y, map_smul]
        change 0 - a • X.tailL 2 0 = 0
        simp
    rw [e] at n ⊢
    rw [map_smul, v] at n
    have na : a = 0 := (mul_eq_zero.mp n).resolve_right
      (mul_ne_zero s.ne (s.desc.run.basin.label_neg _).ne)
    rw [na, zero_smul]

/-! ## Wide metric and ray velocity -/

omit [Weather] in
lemma baseGood {S : Station cfg} (w : S.Winds) : Good 3 S.G :=
  w.opt.good.of_le (by exact_mod_cast show 3 ≤ 4 * cfg.M by have := w.many; omega)

lemma chartGood : Good 3 flatStation.wide :=
  CoreModel.wide_good (k := 3) (baseGood Weather.weather)
    Weather.weather.opt.pos Weather.weather.opt.periodic

omit [Weather] in
lemma rayGood {S : Station cfg} (w : S.Winds) {j : Side} {t : ℝ}
    {z : Phase 3} (n : z.2 ≠ 0) : Ray.Good (S.wide j) 0 t z := by
  refine Ray.good_null.mpr ⟨?_, n⟩
  exact CoreModel.wide_temporal (k := 2) ((baseGood w).of_le (by decide))
    w.opt.pos w.opt.periodic _ _

lemma hor : IsHorizon 2 .outer (flatStation.wide .outer) univ (flatStation.H .outer) := by
  have w := Weather.weather
  have h := (w.opt.horizon .outer).of_le
    (show 2 ≤ (cfg.M : ℕ∞) by exact_mod_cast le_trans (by decide) w.many)
  refine h.change_metric (fun x i g => ?_)
  apply CoreModel.wide_eq (k := 3) (baseGood w) w.opt.pos w.opt.periodic .outer
  exact le_trans (h.rad_mem i g).2.le (by norm_num)

omit [Epoch] [Weather] in
lemma event_cv {t r : ℋ ℝ} {z : ℋ (Phase 3)} {t₀ : ℝ} {z₀ : Phase 3}
    (a : Cv (t - r) t₀) (b : Cv z z₀) :
    Cv (Ray.event t z - X.cons r 0) (Ray.event t₀ z₀) := by
  apply ((cv_pair a b).post eventL.continuous.continuousAt).congr'
  evt []
  rw [show (t - r, z) = (t, z) - (r, 0) by simp, map_sub]
  rfl

lemma speed_cv (j : Side) {t : ℋ ℝ} {z : ℋ (Phase 3)} {t₀ : ℝ} {z₀ : Phase 3}
    (a : Cv (t - echoTime j s.i) t₀) (b : Cv z z₀) (n : z₀.2 ≠ 0) :
    Cv (Ray.event 1 (Ray.rhs (station.wide j) 0 t z))
      (Ray.event 1 (Ray.rhs (flatStation.wide j) 0 t₀ z₀)) := by
  have q := b.post continuous_snd.continuousAt
  have g : Ev (Ray.Good (station.wide j) 0 t z) := by
    evt [Wheel.winds, q.eventually (isOpen_ne.mem_nhds n)] with w h
    exact rayGood w h
  have h := Ray.cvJet_rhs (k := 2) g (rayGood Weather.weather n) q
    (Weather.desc.metric j (event_cv a b)) (CvJet.const (steady 0))
  have p := (cv_pair (steady 1) h.val).post eventL.continuous.continuousAt
  exact p

/-! ## Limiting window -/

structure Slide (j : Side) (t : ℋ ℝ) where
  τ : ℝ
  time : Cv (t - echoTime j s.i) τ
  window : Window flatStation.wide j s.u τ s.z
  distinct : j = .inner → τ ≠ s.u
  inRange : j = .outer → τ ≤ s.last

omit [Weather] in
lemma outer {t : ℋ ℝ} (i : Ev (t ∈ l.lineTimes .outer)) :
    Nonempty (s.Slide .outer t) := by
  let x : ℋ ℝ := t - echoTime .outer s.i
  have a : Ev (l.entry + Ep.mark s.i ≤ x) := by
    evt [i] with h
    simpa [x, echoTime] using add_le_add_left h.1 (Ep.mark s.i)
  have b : Ev (x ≤ l.stop + Ep.mark s.i) := by
    evt [i] with h
    simpa [x, echoTime] using add_le_add_left h.2 (Ep.mark s.i)
  have h : ordinary.Dom x 1 := by
    apply (s.desc.entry.dom.norm.add s.desc.stop.dom.norm).mono_left
    evt [a, b]; price
  obtain ⟨τ, c⟩ := h.exists_cv
  exact ⟨τ, c, le_of_tendsto_of_tendsto s.desc.entry c a,
    (fun e => by cases e), fun _ => le_of_tendsto_of_tendsto c s.desc.stop b⟩

lemma at_slide {b : Book} (d : Scene b.l) {j : Side} {t T : ℋ ℝ}
    (m : b.Moment j t T) (h : ordinary.Dom T 1) (n : ¬ Cv T 0) :
    Nonempty (d.Slide j t) := by
  cases j
  case outer => exact d.outer (m.chart.mono fun p => p.1)
  obtain ⟨r, c⟩ := (m.inner.1.trans h).exists_cv
  have q : Cv (t - Ep.mark d.i) (r + d.u) := by
    apply (c.add d.desc.time).congr'
    evt []; abel
  refine ⟨_, q, le_of_tendsto_of_tendsto q d.desc.finish ?_, fun _ e => n ?_, fun e => by cases e⟩
  · evt [m.chart] with i
    exact sub_le_sub_right i.1 _
  · have : r = 0 := by simpa using e
    subst r
    exact m.inner.2.cv_zero c

namespace Slide
open StableAttractors.Extensions
variable {s} {j : Side} {t : ℋ ℝ} (d : s.Slide j t)

abbrev run (y : Z) := through flatStation.wide j y.1 d.τ y.2
abbrev pt := d.run s.here
abbrev v := (Ray.rhs (flatStation.wide j) 0 d.τ d.pt).1
abbrev J (z : Z) := (fderiv ℝ d.run s.here z).1

lemma good : Ray.Good (flatStation.wide j) 0 d.τ d.pt :=
  s.desc.exits.good chartGood d.window

abbrev trace (j : Side) (t : ℋ ℝ) : ℋ (Z → Phase 3) :=
  fun y => through station.wide j y.1 t y.2

lemma capture : CvJet 2 (trace j t) (Moor.base l) d.run s.here := by
  have x : Cv (Moor.base l - (Ep.mark s.i, 0)) s.here := by
    simpa [Moor.base] using cv_pair s.desc.time s.desc.z
  have c := CvJet.sub_id (k := 2) x
  have g := Weather.desc.jet s.desc.time s.desc.z s.desc.exits j d.time
  exact g.comp_shift (f := fun y : Z => (y.1, t, y.2)) (f₀ := fun y => (y.1, d.τ, y.2))
    (b := (Ep.mark s.i, echoTime j s.i, 0)) (c.fst.prodMk ((CvJet.const d.time).prodMk c.snd))

lemma pt_cv : Cv (l.line j t) d.pt := d.capture.val

lemma photo {b : Book} {s : Scene b.l} (f : s.Slide j t) : Photo b j t f.J f.v where
  root z := by
    have c := Cv.clm_apply (f.capture.fderiv_cv (by decide)) (steady z)
    apply (c.post continuous_fst.continuousAt).congr'
    evt [f.capture.uc.diff (by decide)] with g
    have e : target j t = Prod.fst ∘ trace j t := by
      funext y; simp [target, report, Ray.event, trace]
    rw [e]
    exact (g.hasFDerivAt.fst.fderiv_apply z).symm
  velocity := by
    have c := s.speed_cv j f.time f.pt_cv f.good.snd_ne
    have p := c.post (X.tailL 3).continuous.continuousAt
    exact p

lemma vertical (q : X 3) :
    d.J (0, 0, q) = (fderiv ℝ (through flatStation.wide j s.u d.τ) s.z (0, q)).1 :=
  congrArg Prod.fst (fderiv_right (d.capture.reg.diff (by decide)) (0, q)).symm

lemma annihilate (q : X 3) : d.pt.2 ⬝ᵥ d.J (0, 0, q) = 0 := by
  rw [d.vertical]
  exact (s.desc.exits.taut_through chartGood d.window (0, q)).trans (dotProduct_zero _)

abbrev plane := relay flatStation.wide j s.u d.τ s.z vertPlane

lemma rank {k : ℕ} (p : Projects k d.plane) : Rank k d.J := by
  obtain ⟨w, hw, i⟩ := p
  have a (j : Fin k) : ∃ q : X 3, (w j).1 = d.J (0, 0, q) := by
    obtain ⟨⟨x, q⟩, m, h⟩ := hw j
    change x = 0 at m; subst x
    exact ⟨q, by rw [← h, d.vertical]; rfl⟩
  choose q e using a
  rw [funext e] at i
  exact ⟨q, i⟩

section Exterior
variable (e : s.Slide .outer t)

abbrev endpoint := Ray.event e.τ e.pt
abbrev crosses := gap (flatStation.H .outer) e.endpoint = 0

lemma exterior : 0 < len e.pt.1 ∧ Rank 1 e.J ∧ (e.crosses → Rank 2 e.J) ∧
    Transverse flatStation.wide flatStation.H flatStation.wideZoom design .outer
      s.u e.τ s.z := by
  obtain ⟨_, g, a⟩ := s.desc.aim
  obtain ⟨-, l, r, p, k⟩ := a.outer e.τ ⟨e.window, (e.inRange rfl).trans g.le⟩
  exact ⟨(by norm_num : (0 : ℝ) < 0.2).trans l, e.rank r,
    fun h => e.rank (p (le_of_eq h)), k⟩

end Exterior

lemma one : Rank 1 d.J := by
  cases j
  · obtain ⟨_, _, a⟩ := s.desc.aim
    exact d.rank ((a.inner d.τ d.window).1 (d.distinct rfl))
  · exact d.exterior.2.1

/-! ## Horizon generator at an exterior crossing

In `lift_limit` we check this really is a crossing for the limiting station,
and read the generator V there. Need also a separation property: after slicing
along the ray, V is *not* annihilated by the ray's spatial momentum, unlike
the vertical variations. Otherwise the generator would be aligned with the
ray (null orthogonality); going back along the characteristic to birth this
is impossible by the radius there.
-/

variable (e : s.Slide .outer t)

abbrev conormal := X.tail (Cyl.normal .outer (flatStation.H .outer) e.endpoint)
abbrev gen := (Ray.rhs (flatStation.wide .outer) 0 e.τ (e.pt.1, e.conormal)).1
abbrev V := X.cons 1 e.gen

omit [Weather] in
lemma relative : slice e.v e.V = e.gen - e.v := by
  change e.gen - (1 : ℝ) • e.v = _
  rw [one_smul]

lemma far : 0 < rad e.endpoint := e.exterior.1

lemma normal_ne : e.conormal ≠ 0 := hor.normal_ne (by decide) (mem_univ _) e.far

lemma ne_pos : e.pt.1 ≠ 0 := by
  intro g
  exact e.exterior.1.ne' (by rw [g]; simp)

lemma lift_limit {x : ℋ (X 4)}
    (f : Fleck x (Ray.event t (l.line .outer t)))
    (c : Cv (gap (station.H .outer) x) 0) :
    e.crosses ∧ Cv (exteriorGen x) e.V := by
  have g : Cv (x - X.cons (echoTime .outer s.i) 0) e.endpoint := by
    have p := f.cv.add (event_cv e.time e.pt_cv)
    rw [zero_add] at p
    apply p.congr'
    evt []; abel
  have tail : Cv (X.tailL 3 x) (X.tailL 3 e.endpoint) := by
    apply (g.post (X.tailL 3).continuous.continuousAt).congr'
    evt []; rw [map_sub]; exact sub_zero _
  have gap_cv := gapJet (x := x) (x₀ := e.endpoint) tail e.far (Weather.desc.hor .outer g e.far)
  refine ⟨tendsto_nhds_unique gap_cv.val c, ?_⟩
  have n := (normalJet_of_gap (k := 1) .outer gap_cv).val
  have time : Cv (x 0 - echoTime .outer s.i) e.τ :=
    g.post (continuous_apply (0 : Fin 4)).continuousAt
  exact s.speed_cv .outer time
    (cv_pair tail (n.post (X.tailL 3).continuous.continuousAt)) e.normal_ne

lemma aligned (k : e.pt.2 ⬝ᵥ (e.gen - e.v) = 0) :
    ∃ c : ℝ, 0 < c ∧ e.pt.2 = c • e.conormal := by
  let g := flatStation.wide .outer e.endpoint
  have t : Temporal g := e.good.metric.eventually_temporal.self_of_nhds
  let z := (e.pt.1, e.conormal)
  have j : Ray.Good (flatStation.wide .outer) 0 e.τ z :=
    rayGood Weather.weather e.normal_ne
  have b : g.bil e.V (Ray.vel g 0 e.pt.2) = 0 := by
    rw [Mat.bil_eq_dot, Ray.mv_vel t, dotProduct_comm, Ray.cov, V, X.dot_cons]
    rw [dotProduct_sub, sub_eq_zero] at k
    have h : e.pt.2 ⬝ᵥ e.v = Ray.ham g 0 e.pt.2 := e.good.taut_rhs
    rw [k, h, mul_one, neg_add_cancel]
  have vne : e.V ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨a, n, p⟩ := Oriented.bil_eq_zero t j.lightlike.future
    (Ray.future_vel t le_rfl _) vne b
  rw [j.base, smul_smul] at p
  let c := a * Ray.tick (flatStation.wide .outer) 0 e.τ z
  have q : e.pt.2 = c • e.conormal := by
    change Ray.vel g 0 e.pt.2 = c • Ray.vel g 0 e.conormal at p
    have w := congrArg g.mv p
    rw [Ray.mv_vel t, Mat.mv_smul, Ray.mv_vel t] at w
    exact congrArg X.tail w
  refine ⟨c, lt_of_le_of_ne (mul_nonneg n j.tick_pos.le) ?_, q⟩
  intro h; exact e.good.snd_ne (by rw [q, ← h, zero_smul])

lemma above (x : e.crosses) : e.pt.2 ⬝ᵥ slice e.v e.V ≠ 0 := by
  rw [e.relative]
  intro k
  obtain ⟨c, cp, p⟩ := e.aligned k
  have pos : horPos (flatStation.H .outer) e.τ e.pt.1 = e.pt.1 :=
    hor.pos_eq (mem_univ _) x
  have atLift : horLift .outer (flatStation.H .outer) e.τ e.pt.1 = Ray.dir e.pt := by
    unfold horLift
    rw [pos]
    change Ray.dir (e.pt.1, e.conormal) = _
    rw [← Ray.dir_dil cp]
    congr 1
    exact Prod.ext rfl p.symm
  let b := birth flatStation.wide s.u s.z
  have w : Window flatStation.wide .outer s.u b s.z := le_rfl
  have back := (s.desc.exits.change chartGood e.window w).flows.dflow_dir
  obtain ⟨-, f, unit⟩ := hor.invariant le_rfl
    (fun y i _ => (chartGood.of_le (by decide)).good _ y i)
    (subset_univ (uIcc e.τ b)) e.ne_pos
  rw [atLift, back, Ray.dflow, s.desc.exits.flow_change chartGood e.window w] at f
  have n := (hor.len_lift (mem_univ b) (ne_zero_of_mem_shell unit)).2
  rw [← f] at n
  change len (through _ _ _ b _).1 < _ at n
  rw [(s.desc.exits.birth_iff chartGood w).mpr rfl] at n
  norm_num at n

end Slide

/-! ## The fan of guide directions

Last ingredient: if a root variation moves the event in a fan direction and
doesn't vary the transverse limiting label, then the corresponding slice
variation at crossing is not aligned with sliced V. This one is a direct
transversality input from the limiting aiming certificate; just have to
identify directions and variations.
-/

omit [Weather] in
lemma waist_eq : s.z.1 = (s.o.before flatI).1 := by
  rw [s.desc.z_eq]; rfl

abbrev swept (θ : ℝ) := s.o.sweep flatI θ

omit [Weather] in
lemma swept_ne (θ : ℝ) : (s.swept θ).2 ≠ 0 :=
  s.desc.short.toOk.live.sweep_ne θ

lemma Slide.outrun {s : Scene l} {t : ℋ ℝ} (e : s.Slide .outer t) (x : e.crosses) :
    Outrun l s.swatch e.J e.v e.V where
  rank := e.exterior.2.2.1 x
  above := ⟨dotProductBilin ℝ ℝ e.pt.2, e.annihilate, e.above x⟩
  fan θ hθ z vel y := by
    obtain ⟨r, hr, c⟩ := exists_cv_mem isCompact_Icc hθ
    let p := (Ray.dir (s.swept r)).2
    let b := (Ray.rhs flatI 0 s.u (s.z.1, p)).1
    have n := s.swept_ne r
    have cv := (s.desc.sweep c).post (Ray.dir_reg n).continuousAt
    have v : Cv (fanVel l θ) (X.cons 1 b) := by
      unfold b
      rw [s.waist_eq]
      exact s.speed_cv .inner s.desc.time cv (Ray.dir_ne n)
    have eq := tendsto_nhds_unique vel v
    have j : z = (1, b, z.2.2) :=
      Prod.ext (congrFun eq 0) (Prod.ext (congrArg X.tail eq) rfl)
    have k := e.exterior.2.2.2 x p (Ray.freq_dir n) (s.desc.guide r hr) z.2.2
    rw [e.relative, j]
    apply k
    rw [s.y_d.fderiv]
    rw [j] at y; exact y

lemma forecast {b : Book} (d : Scene b.l) : b.Forecast d.swatch where
  palette := d.palette
  away m h n := by
    obtain ⟨e⟩ := d.at_slide m h n
    exact ⟨_, _, e.photo, e.one⟩
  crossing m f c := by
    obtain ⟨e⟩ := d.outer (m.chart.mono fun i => i.1)
    obtain ⟨x, v⟩ := e.lift_limit f c
    exact ⟨_, _, _, e.photo, v, e.outrun x⟩

end Scene

end Flying

open Flying
attribute [local instance] Weather.watch

-- end internal

public theorem calibration₀ : Usually Calibration := /-impl-/ by
  refine (Watch.usually.and soundings).mono ?_
  rintro _ ⟨_, h⟩
  exact ⟨Watch.moor.schedule, fun {n D l A σ} p =>
    Book.calibrated ⟨n, D, A, l, σ, p, h p⟩⟩

public theorem crossings₀ : Usually Crossings := /-impl-/ by
  refine (Weather.usually.and soundings).mono ?_
  rintro _ ⟨_, h⟩ n D l A σ p q
  let b : Book := ⟨n, D, A, l, σ, p, h p⟩
  obtain ⟨s⟩ := Scene.exists_of b.ok
  exact (s.forecast (b := b)).conclusion q

public theorem waistRank : Usually WaistRank := /-impl-/ by
  refine Weather.usually.mono ?_
  intro _ _ l h
  obtain ⟨s⟩ := Scene.exists_of h
  exact s.palette.steady_aim

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

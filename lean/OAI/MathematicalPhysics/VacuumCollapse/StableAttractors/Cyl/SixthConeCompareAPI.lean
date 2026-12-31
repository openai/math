module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeRideCmp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagFast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

-- internal

/-!
# Through-ray comparison and central cone stability (V B3.6)

It suffices to compare corrected directions separately on the two
cylinders: we recover through-ray comparisons from base-space
observations on the overlap. `B` denotes the comparison time origin
in the interior; exterior uses `-B`.

First the through-ray comparison API (using `RideCmp`); then the
openness proof, concluding with the stability API.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set Ray

/-! ## Through-ray comparison -/

public section Switch

variable {g : ℋ Pair} {g₀ : Pair} {B : ℋ ℝ}
  {u : ℋ ℝ} {u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}

variable (he : Exits g₀ u₀ z₀)
  (hg : Ev (Good 3 g)) (hg₀ : Good 3 g₀) (hu : Cv (u-B) u₀) (hz : Cv z z₀)
include he hg hg₀ hu hz

section

variable (hi : RayCmp (g .inner) B (g₀ .inner))
include hi

theorem Exits.ev : Ev (Exits g u z) := /-impl-/ by
  have d : RideStart g B u z g₀ u₀ z₀ := ⟨hg, hu, hz, ⟨he, hg₀⟩, hi⟩
  exact d.rides.mono fun r => r.exits

theorem Exits.cv_rim {R : ℝ} (hR : R ∈ Icc 0.5 1) :
    Cv (rimTime g R u z - B) (rimTime g₀ R u₀ z₀) := /-impl-/ by
  have d : RideStart g B u z g₀ u₀ z₀ := ⟨hg, hu, hz, ⟨he, hg₀⟩, hi⟩
  exact d.rim hR

theorem Exits.cv_birth : Cv (birth g u z + B) (birth g₀ u₀ z₀) := /-impl-/ by
  have d : RideStart g B u z g₀ u₀ z₀ := ⟨hg, hu, hz, ⟨he, hg₀⟩, hi⟩
  simpa only [TimeCv, sub_neg_eq_add] using d.born

theorem Exits.cv_through (ho : RayCmp (g .outer) (-B) (g₀ .outer))
    {s : Side} {t : ℋ ℝ} {t₀ : ℝ}
    (ht : Cv (t - (if s = .inner then B else -B)) t₀)
    (hw : Ev (Window g s u t z)) :
    Window g₀ s u₀ t₀ z₀ ∧ Cv (through g s u t z) (through g₀ s u₀ t₀ z₀) := /-impl-/ by
  have d : RideCmp g B u z g₀ u₀ z₀ := ⟨⟨hg, hu, hz, ⟨he, hg₀⟩, hi⟩, ho⟩
  exact ⟨d.win ⟨ht, hw⟩, d.stop ⟨ht, hw⟩⟩

end

variable {c : ℋ (Side → Corr)} {D : Set (ℝ × Phase 3)}
  (hc : Ev (∀ s, Corr.Regular 1 (c s)))
  (hi : WeakCmp (g .inner) (c .inner) B (g₀ .inner) D)
  (ho : WeakCmp (g .outer) (c .outer) (-B) (g₀ .outer) univ)
  (hD : ∀ v ≤ endTime g₀ u₀ z₀, (v, dthrough g₀ .inner u₀ v z₀) ∈ D)
include hc hi ho hD

/-- Corrected first variation comparison, fixed times. -/
theorem Exits.cv_linear {s : Side} {t : ℋ ℝ} {t₀ : ℝ}
    (ht : Cv (t - (if s = .inner then B else -B)) t₀)
    (hw : Ev (Window g s u t z)) {v : ℋ (Phase 3)} {v₀ : Phase 3}
    (hv : Cv (fderiv ℝ (Corr.act (c .inner)) (u, z) (0, v)) v₀) :
    Cv (fderiv ℝ (Corr.act (c s)) (t, through g s u t z)
        (0, fderiv ℝ (through g s u t) z v))
      (fderiv ℝ (dthrough g₀ s u₀ t₀) (dir z₀) v₀) := /-impl-/ by
  have d : RideWeak g c B u z g₀ u₀ z₀ D :=
    ⟨⟨⟨hg, hu, hz, ⟨he, hg₀⟩, hi.toRayCmp⟩, ho.toRayCmp⟩, fun s => hc.mono (· s), hi, ho, hD⟩
  exact d.linear hv ⟨ht, hw⟩

end Switch

-- begin internal

/-!
## Openness of the central cone tests

The finite-window tests use comparison of the whole ride. Two issues
arise at degenerating windows:

* Near launch, we bring in a reference plane from a fixed distance
  and use disconjugacy. (One cannot just assume uniformly regular
  short-time Hamiltonian flow in uncorrected variables.)
* At infinity, the test on asymptotic labels puts vertical variations
  outside the fast space. The horizontal principle detects them by
  position even there, and late positions cannot approach a forbidden
  return target, since they freeze onto a horizon.
-/

section

open Function Filter Topology

variable {R : ℝ} {s : Side}

lemma phase_cv {z : ℋ (Phase 3)} (hx : Ev (z.1 ∈ ball 1)) (hf : Ev (freq z = 1)) :
    ∃ z₀, Cv z z₀ ∧ freq z₀ = 1 := by
  obtain ⟨z₀, h, cv⟩ := exists_cv_mem ((ball_compact 1).prod (isCompact_shell 3))
    (x := z) (hx.and hf)
  exact ⟨z₀, cv, h.2⟩

lemma IsHorizon.graph_lift {G : GField} {h : Horizon}
    (hh : IsHorizon 2 s G univ h) {t : ℝ} {x : X 3} (hx : gap h (X.cons t x) = 0) :
    x ≠ 0 ∧ freq (horLift s h t x) = 1 ∧ (horLift s h t x).1 = x := by
  have hn := rad_pos.mp (hh.high_zero hx.ge)
  rw [X.tail_cons] at hn
  refine ⟨hn, hh.freq_lift (by decide) trivial hn, ?_⟩
  change horPos h t x = x
  simpa only [X.tail_cons, X.cons_zero] using hh.pos_eq trivial hx

/-- Limits of graph points must freeze onto the graph, since generator rays
are trapped in the reverse direction. -/
lemma RayCmp.graph {g : ℋ GField} {g₀ : GField} {h : ℋ Horizon} {h₀ : Horizon} {B : ℋ ℝ}
    (m : RayCmp g B g₀) (ha : Ev (IsAttractor 0 s g h)) (ha₀ : IsAttractor 0 s g₀ h₀)
    {t : ℋ ℝ} {t₀ : ℝ} {x : ℋ (X 3)} {x₀ : X 3}
    (ht : TimeCv B t t₀) (hx : Cv x x₀) (he : Ev (gap h (X.cons t x) = 0)) :
    gap h₀ (X.cons t₀ x₀) = 0 := by
  let z : ℋ (Phase 3) := horLift s h t x
  have seg (a : ℋ ℝ) : Ev (Segment g t a z (tube 1)) := by
    evt [ha, he]
    exact ha.hor2.segment_lift ha.side2 _ _ (ha.hor2.graph_lift he).1
  have hf : Ev (freq z = 1) := by
    evt [ha, he]
    exact (ha.hor2.graph_lift he).2.1
  obtain ⟨z₀, cv, -⟩ := phase_cv ((seg t).mono fun r => tube_mem_cons.mp r.start) hf
  have eq := cvEq cv.fst_nhds hx (by
    evt [ha, he]
    exact (ha.hor2.graph_lift he).2.2)
  rw [← eq]
  exact ha₀.hor2.on_graph (ha₀.attracts.mem_of_trapped ha₀.hor2 (fun a _ =>
    (m.ray ht (TimeCv.at_ B a) cv hf (seg _)).1))

/-- Global comparison assumptions. -/
structure ConeClimate (R : ℝ) (g : ℋ Pair) (h : ℋ (Side → Horizon))
    (c : ℋ (Side → Corr)) : Prop where
  attract : Ev (BiAttractor g h)
  corr : Ev (∀ s, Corr.Regular 2 (c s) ∧ ∃ L > (0:ℝ), Corr.Periodic (c s) L)
  model (A : ℋ ℝ) : ∃ (B : ℋ ℝ) (g₀ : Pair) (h₀ : Side → Horizon),
      (∃ a : ℝ, Cv (A-B) a) ∧ ConeTube g₀ h₀ R ∧
      WeakCmp (g .inner) (c .inner) B (g₀ .inner) univ ∧
      WeakCmp (g .outer) (c .outer) (-B) (g₀ .outer) univ

/-- Global assumptions, plus a chosen frozen model. -/
structure ConeFreeze (R : ℝ) (g : ℋ Pair) (h : ℋ (Side → Horizon)) (c : ℋ (Side → Corr))
    (B : ℋ ℝ) (g₀ : Pair) (h₀ : Side → Horizon) : Prop extends ConeClimate R g h c where
  tubePass : ConeTube g₀ h₀ R
  weak (s : Side) : WeakCmp (g s) (c s) (offset s B) (g₀ s) univ

variable {g : ℋ Pair} {h : ℋ (Side → Horizon)} {c : ℋ (Side → Corr)}
    {B : ℋ ℝ} {g₀ : Pair} {h₀ : Side → Horizon}

namespace ConeClimate

variable (e : ConeClimate R g h c)
include e

lemma actual (s : Side) : Ev (IsAttractor 0 s (g s) (h s)) :=
  e.attract.mono fun a => a.attractor s

lemma reg (s : Side) : Ev (Corr.Regular 1 (c s)) :=
  e.corr.mono fun r => (r s).1.of_le (by decide)

lemma model_at (s : Side) (t : ℋ ℝ) :
    ∃ (B : ℋ ℝ) (g₀ : Pair) (h₀ : Side → Horizon) (t₀ : ℝ),
      ConeFreeze R g h c B g₀ h₀ ∧ TimeCv (offset s B) t t₀ := by
  obtain ⟨B, g₀, h₀, ⟨a, cv⟩, tube, i, o⟩ := e.model (offset s t)
  refine ⟨B, g₀, h₀, offset s a, ⟨e, tube, ?_⟩, ?_⟩
  · rintro (_|_) <;> assumption
  · cases s with
    | inner => exact cv
    | outer =>
      refine Cv.congr_ev cv.neg ?_
      evt []
      change -(-t-B) = t - -B
      ring

lemma freezes (s : Side) : Freezes 0 s (g s) (c s) := by
  refine ⟨e.attract.mono (fun a => a.good.side s), e.corr.mono (fun r => (r s).1), fun t => ?_⟩
  obtain ⟨B, g₀, h₀, t₀, f, cv⟩ := e.model_at s t
  exact ⟨offset s B, ⟨_, cv⟩, g₀ s, h₀ s, f.tubePass.attractor s,
    (f.weak s).mono (subset_univ _)⟩

end ConeClimate

variable {t : ℋ ℝ} {t₀ : ℝ}

namespace ConeFreeze

variable (f : ConeFreeze R g h c B g₀ h₀)
include f

lemma frozen (s : Side) : IsAttractor 0 s (g₀ s) (h₀ s) := f.tubePass.attractor s

lemma vertex_conditions (ht : TimeCv B t t₀) {x : ℋ (X 3)} {x₀ : X 3}
    (hx : Cv x x₀) (hr : len x₀ ≤ R) :
    Ev (gap (h .inner) (X.cons t x) < 0) ∧
      Ev (Timelike (g .inner (X.cons t x)) dtCov (X.cons 1 0)) := by
  have mem : X.cons t₀ x₀ ∈ tube R := tube_mem_cons.mpr hr
  have lt := (f.tubePass.small mem).trans_le half_mem.2
  rw [rad_cons] at lt
  have cv := hx.post continuous_len.continuousAt
  have ball : Ev (x ∈ ball 1) := (cv.ev (gt_mem_nhds lt)).mono fun h => h.le
  have cm := (f.weak .inner).val ht hx ball
  refine ⟨?_, (cm.prodMk_nhds tendsto_const_nhds).eventually (f.tubePass.pass _ mem).time.eventually⟩
  by_contra bad
  let y : ℋ (X 3) := horPos (h .inner) t x
  have hy : Ev (gap (h .inner) (X.cons t y) = 0 ∧ len y ≤ len x) := by
    evt [Ev.not_iff.mpr bad, f.attract] with he a
    have hh := a.hor .inner
    have hn := rad_pos.mp (hh.high_zero (not_lt.mp he))
    rw [X.tail_cons] at hn
    rw [gap, rad_cons, not_lt, sub_nonneg] at he
    exact ⟨hh.gap_pos_eq trivial hn, (hh.len_pos_eq trivial hn).le.trans he⟩
  obtain ⟨y₀, -, cy⟩ := exists_cv_mem (x := y) (ball_compact 1) (by
    evt [hy, ball]; exact hy.2.trans ball)
  have le : len y₀ ≤ len x₀ :=
    le_of_tendsto_of_tendsto (cy.post continuous_len.continuousAt) cv (Ev.and_iff.mp hy).2
  have eq := (f.weak .inner).graph (f.actual _) (f.frozen _) ht cy (Ev.and_iff.mp hy).1
  exact (f.tubePass.low (tube_mem_cons.mpr (le.trans hr))).ne eq

variable {z : ℋ (Phase 3)} {z₀ : Phase 3}

lemma nonfast (ht : TimeCv (offset s B) t t₀)
    (hz : Cv z z₀) (hx : Ev (z.1 ∈ ball 1)) (hn : z₀.2 ≠ 0)
    {v : ℋ (Phase 3)} {w : Phase 3} (hv : Cv (corrected (c s) t z v) (fderiv ℝ dir z₀ w))
    (he : w ∉ fast s (g₀ s) (h₀ s) t₀ z₀) :
    Ev (v ∉ fast s (g s) (h s) t z) := by
  rw [Ev.not_iff]
  intro ev
  have hfast := (f.freezes s).fast_limit (f.weak _) (f.frozen _) ht
    (hz.post (dir_reg hn).continuousAt) (fun _ _ => trivial) hv (f.actual _)
    (f.corr.mono fun r => (r s).2) hx (cv_ne hz.snd_nhds (cvK 0) hn) ev
  exact he (((f.frozen s).fast_dir _ (Cv.mem_closed hz.fst_nhds (ball_compact _).isClosed hx)
    hn _).mp hfast)

omit f in
lemma past_iff {g : Pair} {h : Side → Horizon} {z : Phase 3} {t : ℝ}
    (a : BiAttractor g h) (hx : z.1 ∈ ball 1) (hn : z.2 ≠ 0) :
    PastRank g h t z ↔ ∀ v, Probe z v → v ∉ fast .inner (g .inner) (h .inner) t z :=
  fullSky_iff (((a.attractor .inner).label_fixed_reg _ hx hn).differentiableAt (by decide))

lemma past_rank (ht : TimeCv B t t₀) (hz : Cv z z₀) (hx : Ev (z.1 ∈ ball 1))
    (hn : z₀.2 ≠ 0) (h₁ : PastRank g₀ h₀ t₀ z₀) :
    Ev (PastRank g h t z) := by
  have ev : Ev (∀ v, Probe z v → v ∉ fast .inner (g .inner) (h .inner) t z) := by
    refine Ev.forall_imp.mpr fun v hp => ?_
    obtain ⟨w, p, cv⟩ := (f.weak .inner).probe (f.reg _) ht hz hn hx hp
    exact f.nonfast (s := .inner) ht hz hx hn cv ((past_iff f.tubePass.toBiAttractor
      (Cv.mem_closed hz.fst_nhds (ball_compact _).isClosed hx) hn).mp h₁ w p)
  evt [f.attract, hx, cv_ne hz.snd_nhds (cvK 0) hn, ev] with a hx h e
  exact (past_iff a hx h).mpr e

end ConeFreeze

/-! ### Transfer of the individual tests -/

/-- Test a ray, comparing to a unit-frequency frozen launch in the closed tube. -/
structure ConeTrial (R : ℝ) (g : ℋ Pair) (h : ℋ (Side → Horizon)) (c : ℋ (Side → Corr))
    (B u : ℋ ℝ) (z : ℋ (Phase 3)) (g₀ : Pair) (h₀ : Side → Horizon)
    (u₀ : ℝ) (z₀ : Phase 3) : Prop
    extends ConeFreeze R g h c B g₀ h₀, RideWeak g c B u z g₀ u₀ z₀ univ where
  radius : len z₀.1 ≤ R
  unitFreq : freq z₀ = 1

variable {u : ℋ ℝ} {z : ℋ (Phase 3)} {u₀ : ℝ} {z₀ : Phase 3}

lemma ConeFreeze.trial (f : ConeFreeze R g h c B g₀ h₀) (hu : TimeCv B u u₀)
    (hz : Cv z z₀) (hx : len z₀.1 ≤ R) (hf : freq z₀ = 1) :
    ConeTrial R g h c B u z g₀ h₀ u₀ z₀ where
  toConeFreeze := f
  good := f.attract.mono (fun a => a.met₃)
  time := hu
  phase := hz
  base := f.tubePass.rides_here _ hx (ne_of_freq_eq hf)
  inner := (f.weak .inner).toRayCmp
  outer := (f.weak .outer).toRayCmp
  regular := f.reg
  weakIn := f.weak .inner
  weakOut := f.weak .outer
  path _ _ := trivial
  radius := hx
  unitFreq := hf

namespace ConeTrial

variable (d : ConeTrial R g h c B u z g₀ h₀ u₀ z₀)
include d

lemma pass₀ : RayPass g₀ h₀ u₀ z₀ := d.tubePass.ray_pass _ d.radius d.base.nz

lemma ballWin (w : Ev (Window g s u t z)) :
    Ev ((through g s u t z).1 ∈ ball 1) := by
  evt [d.rides, w] with r w
  exact r.len_win w

/-- Vertical test where the ray crosses H. -/
lemma vertical (ht : Ev (t ∈ Icc u (endTime g u z)))
    (he : Ev (gap (h .inner) (event t (through g .inner u t z)) = 0)) :
    Ev (PastRank g h t (through g .inner u t z)) := by
  obtain ⟨a, -, ha⟩ := d.time.between d.top (ht.mono fun h => Icc_subset_uIcc h)
  have p : Stop g B u z .inner t a := ⟨ha, ht.mono fun h => h.2⟩
  have w := d.win p
  have cv := d.stop p
  exact d.past_rank ha cv (d.ballWin p.win) (d.base.stop_ne w) (d.pass₀.vertical _
    ⟨d.time.le_limit ha (ht.mono fun h => h.1), w⟩
    (d.inner.graph (d.actual _) (d.frozen _) ha cv.fst_nhds he))

variable {v : ℋ (Phase 3)}

/-- Vertical launch variation: propagate through to the observation time,
compare as variations in direction. -/
lemma vertical_bendJac (p : Stop g B u z s t t₀) (hp : Ev (Probe z v)) :
    ∃ w, Probe z₀ w ∧ Cv (bendJac g c s u t z v)
      (fderiv ℝ dir (through g₀ s u₀ t₀ z₀) (launchJac g₀ s u₀ t₀ z₀ w)) := by
  obtain ⟨w, P, cv⟩ := d.weakIn.probe (d.reg _) d.time d.phase d.base.nz
    (d.rides.mono fun r => r.exits.start.le.trans half_mem.2) hp
  rw [fderiv_dir_of_tangent d.unitFreq P.level] at cv
  refine ⟨w, P, ?_⟩
  have ho := d.linear cv p
  rw [d.base.norm_linear (d.win p), d.unitFreq, dil_one] at ho
  exact ho

lemma beacon₀ (p : Stop g B u z s t t₀) {w : Phase 3} (hp : Probe z₀ w) :
    launchJac g₀ s u₀ t₀ z₀ w ∉ fast s (g₀ s) (h₀ s) t₀ (through g₀ s u₀ t₀ z₀) :=
  (d.tubePass.full_beacon d.base (d.win p)).mp (d.pass₀.full_beacon s) _ hp

lemma beacon_rank_at (p : Stop g B u z s t t₀) : Ev (FullSky (beacon g h s u) z) := by
  have ev : Ev (∀ v, Probe z v →
      launchJac g s u t z v ∉ fast s (g s) (h s) t (through g s u t z)) := by
    refine Ev.forall_imp.mpr fun v hp => ?_
    obtain ⟨w, P, cv⟩ := d.vertical_bendJac p hp
    exact d.nonfast p.time (d.stop p) (d.ballWin p.win)
      (d.base.stop_ne (d.win p)) cv (d.beacon₀ p P)
  evt [d.attract, d.rides, p.win, ev] with h r w e
  exact (h.full_beacon r w).mpr e

def forbidden (s : Side) (z : Phase 3) : X 3 :=
  match s with
  | .inner => z.1
  | .outer => 0

/-- Sight tests (avoidance and position rank). -/
def Clear (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) : Prop :=
  sight g s u t z ≠ forbidden s z ∧ FullSky (sight g s u t) z

lemma target (s : Side) : Cv (forbidden s z) (forbidden s z₀) := by
  cases s with
  | inner => exact d.phase.fst_nhds
  | outer => exact cv_const

lemma see (hw : Ev (Window g s u t z))
    (test : ∀ v : ℋ (Phase 3), Ev (Probe z v) → Ev ((launchJac g s u t z v).1 ≠ 0)) :
    Ev (FullSky (sight g s u t) z) := by
  have ev : Ev (∀ v, Probe z v → (launchJac g s u t z v).1 ≠ 0) :=
    Ev.forall_imp.mpr test
  evt [d.rides, hw, ev] with r w e
  exact (r.full_sight w).mpr e

lemma clear_finite (p : Stop g B u z s t t₀) (hne : s = .inner → t₀ ≠ u₀) :
    Ev (Clear g s u t z) := by
  have w := d.win p
  refine Ev.and (cv_ne (d.stop p).fst_nhds (d.target s) ?_)
    (d.see p.win fun v hp => ?_)
  · cases s with
    | inner => exact d.pass₀.inner _ w (hne rfl)
    | outer => exact d.pass₀.outer _ w
  · obtain ⟨a, P, cv⟩ := d.vertical_bendJac p hp
    have ca := cv.fst_nhds
    rw [fderiv_dir_fst (d.base.stop_ne w)] at ca
    have nz := cv_ne ca (cvK 0)
      ((d.base.full_sight w).mp (d.pass₀.full_sight w hne) a P)
    evt [nz, d.rides, d.reg s, p.win] with n r c q
    exact (r.bendJac_fst c q v).symm.trans_ne n

lemma clear_late (hw : Ev (Window g s u t z))
    {a : ℋ ℝ} {a₀ : ℝ} (p : Stop g B u z s a a₀)
    (hl : ∀ M : ℝ, Ev (M ≤ s.sign * (t-a))) : Ev (Clear g s u t z) := by
  have seg : Ev (Segment (g s) a t (through g s u a z) (tube 1)) := by
    evt [d.rides, p.win, hw] with r wa wt
    exact r.path wa wt
  refine Ev.and ?_ ?_
  · rw [Ev.not_iff]
    intro ret
    obtain ⟨B', g', h', b, f, hb⟩ := d.model_at s t
    obtain ⟨y, cv, hf⟩ := phase_cv (z := dflow (g s) a t (through g s u a z))
      (seg.mono fun x => tube_mem_cons.mp x.symm.start)
      (seg.mono fun x => x.flows.freq_dflow)
    have hit := (f.weak s).enter (f.frozen s).hor2 (f.frozen s).attracts seg hl hb cv
    have graph := (f.frozen s).hor2.on_graph (z := y) (t := b) (by rw [dir_of_freq hf]; exact hit)
    have eq := cvEq cv.fst_nhds (d.target s) (by
      evt [d.rides, p.win, hw, ret] with r wa wt h
      rw [dflow, r.path_end wa wt]; exact h)
    rw [event, eq] at graph
    cases s with
    | inner =>
      exact (f.tubePass.low (tube_mem_cons.mpr d.radius)).ne graph
    | outer =>
      have hn := rad_pos.mp ((f.frozen .outer).hor2.high_zero graph.ge)
      rw [X.tail_cons] at hn
      exact hn rfl
  · refine d.see hw fun v hp => ?_
    obtain ⟨w, P, cv⟩ := d.vertical_bendJac p hp
    have nf := ((d.frozen s).fast_dir a₀ (d.base.len_win (d.win p))
      (d.base.stop_ne (d.win p)) _).not.mpr (d.beacon₀ p P)
    have nz := (d.freezes s).horizontal_fst_full (d.weak s) (d.frozen s) p.time
      (d.cvDir p) (fun _ _ => trivial) cv nf seg hl
    evt [d.rides, p.win, hw, nz] with r wa wt nz
    rw [← r.launch_change wa wt]
    exact nz

end ConeTrial

/-! ### Sight tests at very short times -/

section Short

lemma rolle {f f' : ℝ → ℝ} {a b : ℝ} (hne : a ≠ b) (he : f a = f b)
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ uIcc a b, f' x = 0 := by
  have h : min a b < max a b ∧ f (min a b) = f (max a b) := by
    rcases hne.lt_or_gt with h|h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨h, he⟩
    · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨h, he.symm⟩
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_zero h.1
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) h.2
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  exact ⟨x, Ioo_subset_Icc_self hx, eq⟩

section

variable {G : Pair} {a b e : ℝ} {q : Phase 3}
    (r : Ride G a q) (w : Window G .inner a b q)
include r w

lemma Ride.rolle (hne : b ≠ a) (he : sight G .inner a b q = q.1) (i : Fin 3) :
    ∃ x ∈ uIcc a b, (rhs (G .inner) 0 x (through G .inner a x q)).1 i = 0 := by
  refine Cyl.rolle (f := fun x => sight G .inner a x q i) hne.symm ?_ ?_
  · rw [he, sight, through, flow_self]
  · intro x hx
    have wx : Window G .inner a x q := hx.2.trans (max_le r.exits.lt.le w)
    exact ((Moves.of_deriv (r.active wx).deriv).fst.apply i).to_deriv

lemma Ride.disconj (hne : b ≠ a) (we : Window G .inner a e q)
    (href : ∀ x ∈ uIcc a b, Projects 2 (prop (G .inner) e x (through G .inner a e q) vertPlane)) :
    FullSky (sight G .inner a b) q := by
  have wa : Window G .inner a a q := r.exits.lt.le
  have seg := (r.path we wa).flows
  have ret : flow (G .inner) 0 e a (through G .inner a e q) = q :=
    (r.path_end we wa).trans flow_self
  have lag := isLag_vertPlane _ |>.transport seg
  rw [ret] at lag
  refine (r.sight_projects w).mpr
    (lag.disconjugate (r.inner.mpr w).flows hne.symm (fun x hx => ?_))
  have wx : Window G .inner a x q := hx.2.trans (max_le wa w)
  have change := prop_change (L := vertPlane) seg (r.path we wx).flows
  rw [ret] at change
  rw [change]; exact href x hx

end

namespace ConeTrial

variable (d : ConeTrial R g h c B u z g₀ h₀ u₀ z₀)
  (p : Stop g B u z .inner t u₀) (hne : Ev (t ≠ u))
include d p

lemma short_stop {x : ℋ ℝ} (hx : Ev (x ∈ uIcc u t)) :
    Stop g B u z .inner x u₀ := by
  refine ⟨by simpa [offset] using d.time.between p.time hx, ?_⟩
  evt [d.rides, p.win, hx] with r w h
  exact h.2.trans (max_le r.exits.lt.le w)

include hne

lemma short_displaced : Ev (sight g .inner u t z ≠ z.1) := by
  rw [Ev.not_iff]
  intro ret
  have hp := d.tubePass.pass (event u₀ z₀) (tube_mem_cons.mpr d.radius)
  have good := d.base.ray_good (s := .inner) d.base.exits.lt.le
  rw [through, flow_self] at good
  refine Blade.vertical_not_time good hp.time ?_
  funext i
  have ev : Ev (∃ x ∈ uIcc u t, (rhs (g .inner) 0 x (through g .inner u x z)).1 i = 0) := by
    evt [d.rides, p.win, hne, ret] with r w ne eq
    exact r.rolle w ne eq i
  obtain ⟨x, hx, he⟩ := Ev.exists_and.mp ev
  have q := d.short_stop p hx
  have eq := cvEqK ((d.slope q).post (continuous_apply i).continuousAt) he
  rw [through, flow_self] at eq
  exact eq

lemma short_clear : Ev (Clear g .inner u t z) := by
  obtain ⟨a, ha⟩ := exists_lt u₀
  let e : ℋ ℝ := a+B
  have q : Stop g B u z .inner e a :=
    d.insideStop (.at_ B a) (ha.trans d.base.exits.lt)
  have w := d.win q
  have rank₀ : Projects 2 (prop (g₀ .inner) a u₀ (through g₀ .inner u₀ a z₀) vertPlane) :=
    vert_symm (d.base.inner.mpr w).flows
      ((d.base.sight_projects w).mp (d.pass₀.full_sight w (fun _ => ha.ne)))
  have ref : Ev (∀ x ∈ uIcc u t,
      Projects 2 (prop (g .inner) e x (through g .inner u e z) vertPlane)) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    have qx := d.short_stop p hx
    exact d.weakIn.vertical_projects (d.reg _) q.time (d.stop q)
      (d.base.stop_ne w) qx.time (by
        evt [d.rides, q.win, qx.win] with r w w'
        exact r.path w w') (fun _ _ => trivial) rank₀
  refine Ev.and (d.short_displaced p hne) ?_
  evt [d.rides, p.win, hne, q.win, ref] with r w ne we h
  exact r.disconj w ne we h

end ConeTrial
end Short

/-! ### Putting the tests together -/

lemma TimeCv.long_or_bounded (s : Side) (hu : TimeCv B u u₀)
    (hn : Ev (0 ≤ s.sign * (t-u))) :
    (∀ M : ℝ, Ev (M ≤ s.sign * (t-u))) ∨ ∃ b, TimeCv B t b := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨M, hM⟩ := not_forall.mp h
  obtain ⟨m, -, cv⟩ := exists_cv_mem isCompact_Icc
    (show Ev (s.sign * (t-u) ∈ Icc 0 M) by
      evt [hn, Ev.not_iff.mpr hM] with l r
      exact ⟨l, (not_le.mp r).le⟩)
  refine ⟨_, Cv.congr_ev (((cvK s.sign).mul cv).add hu) ?_⟩
  evt []
  rw [Side.sign_cancel]
  exact sub_add_sub_cancel _ _ _

namespace ConeTrial

variable (d : ConeTrial R g h c B u z g₀ h₀ u₀ z₀)
include d

/-- Anchor clock for each chart: the rim passage always compares. -/
lemma anchor (s : Side) : ∃ (a : ℋ ℝ) (a₀ : ℝ), Stop g B u z s a a₀ ∧
    Ev (∀ t, Window g s u t z → 0 ≤ s.sign * (t-a)) := by
  cases s with
  | inner =>
    refine ⟨_, _, ⟨d.top, by evt []; exact le_rfl⟩, ?_⟩
    evt []
    intro x hx
    simpa [Side.sign] using (show x ≤ endTime g u z from hx)
  | outer =>
    refine ⟨_, _, ⟨d.born, by evt []; exact le_rfl⟩, ?_⟩
    evt []
    intro x hx
    simpa [Side.sign] using (show birth g u z ≤ x from hx)

lemma clear_all (s : Side) :
    Ev (∀ t, Window g s u t z → (s = .inner → t ≠ u) → Clear g s u t z) := by
  obtain ⟨a, a₀, p, e⟩ := d.anchor s
  refine Ev.forall_imp.mpr fun t hw => Ev.imp_iff.mpr fun ne => ?_
  rcases p.time.long_or_bounded s (t := t) (by evt [e, hw]; exact e _ hw) with hl|⟨b, cv⟩
  · exact d.clear_late hw p hl
  · by_cases ht : s = .inner → b ≠ u₀
    · exact d.clear_finite ⟨cv, hw⟩ ht
    · push Not at ht
      rcases ht with ⟨rfl, rfl⟩
      exact d.short_clear ⟨cv, hw⟩ (ne.mono fun h => h rfl)

lemma beacon_rank (s : Side) : Ev (FullSky (beacon g h s u) z) := by
  obtain ⟨a, a₀, p, -⟩ := d.anchor s
  exact d.beacon_rank_at p

lemma ray : Ev (RayPass g h u z) := by
  have ver : Ev (∀ t, t ∈ Icc u (endTime g u z) →
      gap (h .inner) (event t (through g .inner u t z)) = 0 →
      PastRank g h t (through g .inner u t z)) :=
    Ev.forall_imp.mpr fun _ hw => Ev.imp_iff.mpr (d.vertical hw)
  evt [d.rides, d.clear_all .inner, d.clear_all .outer, d.beacon_rank .inner,
      d.beacon_rank .outer, ver] with r i o hp hf v
  refine ⟨r.exits, fun _ w n => (i _ w fun _ => n).1, fun _ w => (o _ w (by simp)).1,
    ?_, hp, hf, v⟩
  intro l x hx ha
  have w := Leg.window r.exits hx
  cases l with
  | past => exact (i _ w fun _ => ha.resolve_left (by decide)).2
  | future => exact (i _ w fun _ => ha.resolve_left (by decide)).2
  | outer => exact (o _ w (by simp)).2

end ConeTrial

namespace ConeClimate

variable (e : ConeClimate R g h c)
include e

lemma vertex (t : ℋ ℝ) {x : ℋ (X 3)} {x₀ : X 3} (hx : Cv x x₀) (hr : len x₀ ≤ R) :
    Ev (ConePass g h (X.cons t x)) := by
  obtain ⟨B, g₀, h₀, a, f, cv⟩ := e.model_at .inner t
  obtain ⟨low, time⟩ := f.vertex_conditions cv hx hr
  have rays : Ev (∀ p ≠ 0, RayPass g h t (x, p)) := by
    refine Ev.forall_imp.mpr fun p hn => ?_
    obtain ⟨q, hq, cq⟩ := exists_cv_mem (isCompact_shell 3)
      (x := (dir (x, p)).2) (hn.mono fun h => freq_dir h)
    have trial := f.trial cv (hx.prodMk_nhds cq) hr hq
    have ev : Ev (RayPass g h t (dir (x, p))) := trial.ray
    evt [ev, e.attract, hn] with pass ha hn
    rw [← dil_dir (x, p)]
    exact pass.scale ha (freq_pos.mpr hn)
  evt [low, time, rays]
  exact ⟨low, time, by rw [X.cons_zero, X.tail_cons]; exact rays⟩

lemma tube_near {r : ℋ ℝ} (hr : Cv r R) : Ev (ConeTube g h r) := by
  have ev : Ev (∀ x ∈ tube r, ConePass g h x) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨M, hM⟩ := exists_gt R
    obtain ⟨y, -, cv⟩ := exists_cv_mem (x := X.tail x) (ball_compact M) (by
      evt [hr.ev (gt_mem_nhds hM), hx] with lt le
      exact (tube_mem.mp le).trans lt.le)
    have le := le_of_tendsto_of_tendsto (cv.post continuous_len.continuousAt) hr hx
    evt [e.vertex (x 0) cv le] with v
    simpa using v
  evt [e.attract, ev] with a p
  exact ⟨a, p⟩

end ConeClimate

lemma ConeClimate.transfer (e : ConeClimate R g h c) :
    ∃ r > R, Ev (ConeTube g h r) :=
  Spillover.right fun _ h _ => e.tube_near h

lemma strong_climate (d : ConeTube g₀ h₀ R) (ha : Ev (BiAttractor g h))
    (hp : ∃ M : ℝ, Ev (∃ L ∈ Ioc 0 M, ∀ s, Periodic (g s) L))
    (hm : ∀ s : Side, MetCmp 2 (g s) 0 (g₀ s)) :
    ConeClimate R g h (fun _ => Corr.id) := by
  obtain ⟨M, ev⟩ := hp
  obtain ⟨L, hL⟩ := Ev.exists_iff.mp ev
  refine ⟨ha, ?_, fun A => ?_⟩
  · evt []
    exact fun _ => ⟨Corr.regular_id _, 1, zero_lt_one, Corr.periodic_id _⟩
  · obtain ⟨n, a, cv⟩ := cv_anchor A L ⟨M, (Ev.and_iff.mp hL).1⟩
    have weak (s : Side) : WeakCmp (g s) Corr.id (offset s (n*L)) (g₀ s) univ := by
      refine MetCmp.weak (MetCmp.shift (hm s) ?_) (ha.mono fun h => h.side₂ s) (d.side₂ s)
      evt [hL]
      rw [sub_zero]
      have p := (hL.2 s).int_mul n
      cases s with
      | inner => exact p
      | outer => exact p.neg
    exact ⟨n*L, g₀, h₀, ⟨a, cv⟩, d, weak .inner, weak .outer⟩

lemma fixed_climate (d : ConeTube g₀ h₀ R) : ConeClimate R g₀ h₀ (fun _ => Corr.id) := by
  obtain ⟨L, l, p⟩ := d.period
  exact strong_climate d (Ev.const_iff.mpr d.toBiAttractor)
    ⟨L, Ev.const_iff.mpr ⟨L, ⟨l, le_rfl⟩, fun s => (p s).1⟩⟩
    (fun s => fixed_met_cmp (d.side₂ s))

end

-- end internal

/-! ## Cone stability

Conventionally state transfer for nonnegative tube radii for API
(negative: tube assumption degenerate).
-/

public section

section
variable {g : Pair} {h : Side → Horizon} {R R' : ℝ}

lemma CenterCones.tube (hc : CenterCones g h) (hg : BiAttractor g h) :
    ConeTube g h 0 := /-impl-/ by
  refine ⟨hg, fun x hx => ?_⟩
  have hz : X.tail x = 0 := not_ne_iff.mp (mt rad_pos.mpr ((tube_mem.mp hx).not_gt))
  simpa [← hz] using hc (x 0)

lemma ConeTube.center (hc : ConeTube g h R) (hR : 0 ≤ R) : CenterCones g h := /-impl-/ by
  intro u
  exact hc.pass _ (tube_mem.mpr (by simpa))

lemma ConeTube.mono (hc : ConeTube g h R) (hR : R' ≤ R) : ConeTube g h R' := /-impl-/ by
  exact ⟨hc.toBiAttractor, fun x hx => hc.pass x (tube_mem.mpr ((tube_mem.mp hx).trans hR))⟩

/-- Closed eligible tubes can be enlarged. -/
theorem ConeTube.enlarge (hc : ConeTube g h R) (_hR : 0 ≤ R) :
    ∃ R' > R, ConeTube g h R' := /-impl-/ by
  obtain ⟨r, hr, e⟩ := (fixed_climate hc).transfer
  exact ⟨r, hr, Ev.const_iff.mp e⟩

end

variable {R : ℝ} {g : ℋ Pair} {h : ℋ (Side → Horizon)}

/-- V B3.6: central cone transfer (also into a tube, e.g. from R=0).
    The time B of freezing need only be a bounded distance from the
    time A in question; useful with repeated-period comparisons. -/
theorem transfer_cones (c : ℋ (Side → Corr))
    (hg : Ev (BiAttractor g h)) (_hR : 0 ≤ R)
    (hc : Ev (∀ s, Corr.Regular 2 (c s) ∧ ∃ L > (0:ℝ), Corr.Periodic (c s) L))
    (freeze : ∀ A : ℋ ℝ, ∃ (B : ℋ ℝ) (g₀ : Pair) (h₀ : Side → Horizon),
      (∃ a : ℝ, Cv (A-B) a) ∧ ConeTube g₀ h₀ R ∧
      WeakCmp (g .inner) (c .inner) B (g₀ .inner) univ ∧
      WeakCmp (g .outer) (c .outer) (-B) (g₀ .outer) univ) :
    ∃ R' > R, Ev (ConeTube g h R') := /-impl-/ by
  exact ConeClimate.transfer (c := c) ⟨hg, hc, freeze⟩

/-- Convenient special case for fixed-period or bounded-period
    high-regular perturbations (V B2.4). -/
theorem ConeTube.transfer {g₀ : Pair} {h₀ : Side → Horizon}
    (hc : ConeTube g₀ h₀ R) (_hR : 0 ≤ R)
    (hg : Ev (BiAttractor g h))
    (hp : ∃ M : ℝ, Ev (∃ L ∈ Ioc 0 M, ∀ s, Periodic (g s) L))
    (hm : ∀ s : Side, MetCmp 2 (g s) 0 (g₀ s)) :
    Ev (ConeTube g h R) := /-impl-/ by
  apply (strong_climate hc hg hp hm).tube_near
  exact tendsto_const_nhds

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

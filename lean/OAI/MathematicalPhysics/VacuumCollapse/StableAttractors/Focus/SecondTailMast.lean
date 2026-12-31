module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailCuspScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Band.SecondTailWaveTest
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailCentering
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTransportFormula
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusBoothSweep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Petal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusPlotAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

/-!
# Testing the slow metric plot

For the slow terms in the pencil, through a given tick of a score,
build a plot that's well suited to the wave test:

* Any score: reference pedal (the high plot), regular in spacetime.
* `Sustain`: with the trench solved through that tick, get a plot
  with the correct metric coefficients by adding a cusp and a
  higher-order tail.
* `Mast`: on a centered shell at small depth, we have all the
  slow-wave estimates and cancellations needed for `WaveTest`.

Results for both means and fast residuals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped EvRW
open Band Stem Veil ER Cyl Gauge Filter Topology Set Tail
open scoped Accelerate

local notation "𝔓" => ℝ × ℝ

/-!
## Building the plot

Use a regular pedal, the high (trimmed) plot. It dictates the geometry
for assessing linear terms and the base for nonlinear estimates.
Near the axis this gives precisely the setting lanes, entirely from
the pose and fixed settings. In particular the Taylor coefficients
of the pedal's own residual are themselves regular here.

Concretely:
* `Collar` chooses a fixed radius with temporality for the regular
  base, via periodicity (uniform in time).
* `Score.pedal`: the pedal is regular, with unweighted, unit-cost
  symbol bounds even jointly in the parameters. For its jet at
  parameter zero we can use the ordinary gauge. `Score.safe`
  gets safety in the temporal domain in the collar; thus `Score.pedal_F`
  controls the plotted residual there.

We also build the plotted slow metric `plank`. We need this plot
to have the right Taylor coefficients *and* a good gap between its
high-order part (relative to trimmed regular) and the suggested cusp,
to enable direct plotted estimates. So instead of the raw metric plot, we
synthesize it as the trimmed regular plot plus `swell`, where
`swell` = suggested cusp plus overhang (gap to the required tick).
See `plank_joint`, `plank_tc` and later `Mast`.
-/

section
variable {c : Source.Config} {j : Job c} {G : Gauge} {I : Set ℝ}

namespace Logbook
variable (b : Logbook c) (j : Job c) (z : Tick)

/-- Pedal for the wave plot: trimmed metric and pulled frozen
settings on that plot, providing the regular background. -/
def pedal : Pedal :=
  ⟨fun p => (b.high j p).metric,
   fun p => pullFrozen (b.high j p).phi j.base.par.base⟩

/-- Finite jet of gap. Bound at remainder order on solved ticks! -/
def overhang := steps z (fun t => tc t (b.gap j))

def swell : Lane (Ten ℝ) := (fun p => (b.high j p).cusp j) + b.overhang j z

def plank := (b.pedal j).g + b.swell j z

end Logbook

/-! ### A temporal collar -/

abbrev shore (r : ℝ) : Set Pt := {x | ‖X.tail x - focus‖ < r}

lemma shore_open (r : ℝ) : IsOpen (shore r) :=
  isOpen_lt (X.continuous_tail.sub continuous_const).norm continuous_const

lemma disk {x : ℋ Pt} (hx : Stem.near x) {r : ℝ} (hr : 0 < r) : Ev (x ∈ shore r) := by
  have h := hx.ev (Metric.ball_mem_nhds focus hr)
  simpa only [Metric.mem_ball, dist_eq_norm, shore, Set.mem_ofPred] using h

/-- Positive collar with temporality of the regular base,
up to and including its rim. -/
structure Collar (j : Job c) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 0.04
  rim (x : Pt) (_ : ‖X.tail x - focus‖ ≤ r) : Temp ((j.chord.under j).metric x)

lemma Collar.in_tube {r} (h : Collar j r) : shore r ⊆ tube 1 :=
  fun _ hx => (Petal.near ((le_of_lt hx).trans h.small)).le

variable [c.Ready]

namespace Ground
variable (h : Ground j)
include h

lemma slab (x : ℋ Pt) :
    ordinary.Sym ⊤ (j.chord.under j).metric x 1 1 :=
  h.chord_tame.sym_under h (.inl rfl) x (Ev.all trivial)

lemma slab_axis (t : ℝ) : Temp ((j.chord.under j).metric (X.cons t focus)) := by
  have e : (j.chord.under j).metric (X.cons t focus) = j.chord.metric (X.cons t focus) := by
    have d := mem_closure_iff_frequently.mp (h.acoustic.dense t)
    apply tendsto_nhds_unique_of_frequently_eq (h.slab _).uc.cAt.continuousAt
      (h.tuned t).metric.continuousAt
    exact d.mono fun _ hx => h.core_agrees _ (interior_subset hx)
  rw [e]
  exact Booth.Base.temporal h (h.axis_mem t)

lemma rim {x : ℋ Pt} (hx : Ev (x ∈ tube 1)) :
    ∃ p : Pt, Cv (X.tail x) (X.tail p) ∧ Cv ((j.chord.under j).metric x) ((j.chord.under j).metric p) := by
  obtain ⟨n, p, sw⟩ := Booth.Base.sweep h hx
  have per : (j.chord.under j).Periodic j := Chord.Beat.under (pin := false) h h.station_periodic
  refine ⟨p, ?_, sw.periodic_cv (h.slab _).uc.cAt.continuousAt per.metric⟩
  simpa only [Job.echo_tail] using Cv.post sw X.continuous_tail.continuousAt

lemma collar {s : ℝ} (hs : 0 < s) : ∃ r ≤ s, Collar j r := by
  -- All infinitesimal thicknesses work, by allowing the rim to limit to the axis.
  have u : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x : Pt, ‖X.tail x - focus‖ ≤ r →
      Temp ((j.chord.under j).metric x) := by
    apply eventually_of_follows
    intro r hr
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have ht := hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 0.04))
    obtain ⟨p, hv, hp⟩ := h.rim (x := x)
      ((hx.and ht).mono fun a => (Petal.near (a.1.trans a.2)).le)
    have he : ‖X.tail p - focus‖ ≤ 0 :=
      le_of_tendsto_of_tendsto (hv.sub tendsto_const_nhds).norm hr hx
    have eq : X.tail p = focus := by simpa [sub_eq_zero] using he
    apply hp.ev (open_temp.mem_nhds ?_)
    simpa [← eq] using h.slab_axis (p 0)
  obtain ⟨r, ⟨hr, hp⟩, hu⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min hs (by norm_num : (0:ℝ) < 0.04)))).and
      (eventually_nhdsWithin_of_eventually_nhds u)).exists
  exact ⟨r, (le_min_iff.mp hp).1, hr, (le_min_iff.mp hp).2, hu⟩

/-! ### Regular pedal bounds -/

variable {q : ℋ (𝔓 → Chord c)} {x : ℋ Pt}

lemma pedal_jet (hx : Ev (x ∈ tube 1)) (ho : Ev (q 0 = j.chord.under j))
    (hp : ordinary.Safe {v | Source.Pose.Valid v} ((q 0).slots (x 0)).pose)
    (hs : G.Sym ⊤ (fun z => (q z.1).slots z.2) (0, x 0) 1 1)
    (hg : G.Sym ⊤ (fun z => (q z.1).metric z.2) (0, x) 1 1) :
    G.Sym ⊤ (fun z => (pullFrozen (q z.1).phi j.base.par.base).input (q z.1).metric z.2)
      (0, x) 1 1 := by
  apply Sym.pi
  intro i; cases i with
  | g i => exact hg.apply i
  | p s i => exact (Petal.fiberPDs (M := ⊤) hg [s]).apply i
  | q s t i => exact (Petal.fiberPDs (M := ⊤) hg [s, t]).apply i
  | data i =>
    -- Pull settings along the pose, using also convergence of the Jacobian.
    have rot := Petal.Ride.slots (M := ⊤) hs hp
    obtain ⟨n, p, sw⟩ := Booth.Base.sweep h hx
    let φ := fun [Cur] p => (q p).phi
    have rig : Booth.Rig G 0 x φ := by
      refine ⟨rot.phi, _, ?_, Booth.Base.path_det h true p⟩
      refine (Booth.Base.jac_cv h true sw).congr_ev ?_
      evt [ho]; dsimp only [φ]; rw [ho]; rfl
    have hy : Ev (φ 0 x ∈ tube 1) := by
      evt [hx, hp.mem] with hx hp
      exact Petal.chart_tube hx hp
    have hf := (Booth.Base.fixed_periodic h).sym_tube (G := G)
      h.acoustic.pos (Booth.Base.fixed_smooth h) hy
    have transmit := rig.send_sym (u := fun _ => Booth.lab j.base.par.base) (r := fun _ => 0)
      (Petal.lift hf 0 ⊤) Sym.zero
    simp only [Booth.send_zero] at transmit
    exact transmit.apply (.setting i)

end Ground

namespace Score

variable {b : ℋ (Logbook c)} (h : Score j G I b)
include h

lemma under : Ev (b.high j 0 = j.chord.under j) :=
  h.card.mono Scorecard.high_origin

local notation "q" => b.high j

lemma pose {t : ℋ ℝ} (ht : Ev (t ∈ I)) :
    ordinary.Safe {v | Source.Pose.Valid v} ((q 0).slots t).pose :=
  h.high.pose_safe .zero ht _

lemma seat {t : ℋ ℝ} (ht : Ev (t ∈ I)) :
    ordinary.Sym ⊤ (q 0).slots t 1 1 := by
  evrw [h.under]
  exact (h.ground.chord_tame (G := ordinary) (I := I)).slots _ ht

lemma ridge (x : ℋ Pt) :
    ordinary.Sym ⊤ (q 0).metric x 1 1 := by
  evrw [h.under]
  exact h.ground.slab _

variable {x : ℋ Pt} (ht : Ev (x 0 ∈ I))
include ht

lemma pedal (hx : Ev (x ∈ tube 1)) :
    G.Sym ⊤ (Function.uncurry (b.pedal j).jet) (0, x) 1 1 :=
  h.ground.pedal_jet hx h.under (h.pose ht) (h.high.slots .zero ht) (h.high.metric .zero ht)

lemma pedal_plain (hx : Ev (x ∈ tube 1)) :
    ordinary.Dom ((b.pedal j).jet 0 x) 1 :=
  (h.ground.pedal_jet («q» := fun _ => q 0) hx h.under (h.pose ht)
    (Petal.lift (h.seat ht) 0 ⊤) (Petal.lift (h.ridge x) 0 ⊤)).val

variable {r : ℝ} (hr : Collar j r) (hx : Ev (x ∈ shore r))
include hr hx

lemma safe : G.Safe jetDom ((b.pedal j).jet 0 x) := by
  have htube := hx.mono fun hx => hr.in_tube hx
  obtain ⟨v, hv⟩ := (h.pedal_plain ht htube).exists_cv
  have cv : Cv ((j.chord.under j).metric x) v.g := by
    refine (hv.post cont_g.continuousAt).congr_ev ?_
    evt [h.under] with he
    change (q 0).metric x = _
    rw [he]
  obtain ⟨p, hpt, hpg⟩ := h.ground.rim htube
  apply hv.safe (open_jet.mem_nhds _)
  change Temp v.g
  rw [tendsto_nhds_unique cv hpg]
  exact hr.rim _ (le_of_tendsto ((hpt.sub tendsto_const_nhds).norm) (hx.mono fun e => le_of_lt e))

lemma pedal_F :
    G.Sym ⊤ (Function.uncurry (b.pedal j).F) (0, x) 1 1 :=
  (h.pedal ht (hx.mono fun hx => hr.in_tube hx)).smooth localF_smooth (h.safe ht hr hx)

end Score

namespace Scorecard

variable {b : Logbook c} (h : Scorecard j b)
include h

lemma pedal_smooth {x : Pt} (hx : x ∈ tube 1) :
    CAt ⊤ (Function.uncurry (b.pedal j).jet) (0, x) :=
  ((h.score (x 0+1)).pedal (Ev.all (lt_add_one (x 0))) (Ev.all hx)).uc.cAt

lemma pedal_true {x : Pt} {r : ℝ} (hr : Collar j r) (hx : x ∈ shore r) :
    (b.pedal j).jet 0 x ∈ jetDom := by
  change Temp ((b.high j 0).metric x)
  rw [h.high_origin]
  exact hr.rim _ (le_of_lt hx)

lemma pedal_port {x : Pt} (hx : x ∈ tube 1) :
    CAt ⊤ (fun z => Ports.mk (((b.pedal j).ice z.1).data z.2) 0) (0, x) := by
  apply contDiffAt_pi.mpr
  intro i; cases i with
  | drive i => exact contDiffAt_const
  | setting i => exact contDiffAt_pi.mp (h.pedal_smooth hx) (.data i)

lemma swell_joint {x} (hx : x ∈ j.arena) (z) :
    CAt ⊤ (Function.uncurry (b.swell j z)) (0, x) :=
  (h.cusp_joint x hx).add (steps_smooth _ fun _ _ => reg_plotCoeff (h.gap_joint hx) _)

lemma plank_joint {x} (hx : x ∈ j.arena) (z) :
    CAt ⊤ (Function.uncurry (b.plank j z)) (0, x) :=
  (h.high_metric x).add (h.swell_joint hx z)

omit [c.Ready] in
lemma swell_below (z p) : EqOn (b.swell j z p) 0 (Stem.below j) := by
  intro x hx
  have ht (t) : tc t (b.gap j) x = 0 := h.gap_tc_below t hx
  simp [Logbook.swell, h.cusp_below p hx, Logbook.overhang, steps, ht]

lemma plank_tc {z t} (ht : t ≤ z) (hs : ∀ i ≤ t, b.error j i = 0) (x) :
    tc t (b.plank j z) x = b.metric t x := by
  have hor : CAt ⊤ (fun p => b.overhang j z p x) 0 := by
    unfold Logbook.overhang steps
    exact ContDiffAt.sum fun t _ => t.mono_c.contDiffAt.smul contDiffAt_const
  have eq : plotCoeff t (fun p => b.overhang j z p x) =
      b.metric t x - b.cusp j t x - b.basement j t x :=
    (tc_steps ht _ _).trans (h.gap_tc hs x)
  have hg : CAt ⊤ (fun p => (b.high j p).metric x) 0 :=
    at_p (h.high_metric x)
  change plotCoeff t (fun p => (b.high j p).metric x +
    ((b.high j p).cusp j x + b.overhang j z p x)) = _
  rw [plotCoeff_add _ hg ((h.cusp_center x).add hor), plotCoeff_add _ (h.cusp_center x) hor,
    h.high_metric_tc hs, h.high_cusp_tc hs, eq]
  abel

end Scorecard

/-- A solved regular lane, with no lid restrictions on equations
and the current lid for estimates. -/
structure Sustain (j : Job c) (G : Gauge) (I : Set ℝ) (b : ℋ (Logbook c)) (z : Tick) : Prop
    extends Score j G I b where
  sings : Ev (∀ i ≤ z, b.error j i = 0)
  laid (t : Tick) (_ : t ≤ z) : Trench j G I b t

end

open Wedge Petal

/-!
## Wave estimates

Test the wave chart at a centered shell at small depth
(`Mast`, extending `Sustain` for the slow tick). This gives
the background estimates for `WaveTest`:

* `calyx`: regular pedal supplies the geometry; trim is key
  to the exact velocity germ.
* `dress`: estimate the linearized wave operator around the pedal
  via its lab version on this geometry. `swell`: on the cusp
  we have cancellation; on the overhang lose one order only.
* `test`: ready for Taylor expansion, in particular suitable for
  mean estimates. No sharp wave estimates for the oscillations are
  needed here.
* `eik`: eikonal bound on the full slow background via the
  comoving phase gain (`pulse`).

For fast terms `Jack` adds wave estimates for TT lifts.
-/

variable {G : Gauge}

/-! ### Unit-cost parameters

For `Shell` use `X 2`; for Taylor plots use the pair `𝔓`.
-/

def pair : X 2 →L[ℝ] 𝔓 := (ContinuousLinearMap.proj 0).prod (.proj 1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F ι]
    [Fintype ι] {f : ℋ (𝔓 × F → E)} {x : ℋ F} {d : ℋ (ι → ℝ)} {s : ℋ ℝ}

lemma sym_pair :
    G.Sym ⊤ f (0, x) (Sum.elim 1 d) s ↔
    G.Sym ⊤ (fun z => f (pair z.1, z.2)) (0, x) (Sum.elim 1 d) s := by
  constructor
  · exact fun h => h.comp (x := (0, x)) (f := fun z => (pair z.1, z.2))
      (((drift_linear pair).fits_one.comp .fst_proj).prodMk .snd_proj)
  · intro h
    let back : 𝔓 →L[ℝ] X 2 := .pi ![.fst ℝ ℝ ℝ, .snd ℝ ℝ ℝ]
    rw [← map_zero back] at h
    exact h.comp (x := (0, x)) (f := fun z => (back z.1, z.2))
      (((drift_linear back).fits_one.comp .fst_proj).prodMk .snd_proj)

lemma pair_one (h : G.Sym ⊤ f (0, x) 1 s) :
    G.Sym ⊤ (fun z => f (pair z.1, z.2)) (0, x) 1 s := by
  rw [← Sum.elim_one_one] at h ⊢
  exact sym_pair.mp h

end

variable {c : Source.Config} [c.Ready] {j : Job c} {b : ℋ (Logbook c)} {I : Set ℝ}

/-! ### Setting up the shell -/

namespace Logbook
variable (b : Logbook c) (j : Job c) (p : X 2)

/-- Trimmed chord over `X 2`. The desk gives the lab operator;
`mast` is the pedal metric in lab components. -/
abbrev cross := b.high j (pair p)
abbrev desk := (b.cross j p).desk j
abbrev mast := ((b.cross j p).play j).G

end Logbook

lemma Score.calyx (h : Score j G I b) {t : ℋ ℝ} (ht : Ev (t ∈ I)) :
    Calyx j G 0 ⊤ (b.cross j) t := by
  refine ⟨fun y _ => pair_one (h.high.metric (x := X.cons _ y) .zero ht), fun _ _ => h.ridge _,
    pair_one (h.high.slots .zero ht), h.seat ht, h.pose ht,
    h.high.metric_safe .zero ht _, ?_⟩
  have hi := h.concert.past.open_set
  evt [h.concert.resolves .zero, ht] with hc ht
  filter_upwards [(pair.continuous.continuousAt.comp continuousAt_fst).eventually hc,
    continuousAt_snd.eventually (hi.mem_nhds ht)] with z hp hz
  exact (hp z.2 hz).velocity

namespace Center
variable (z : Center j G)

/-- Measure symbols for the Taylor plot (`glass`) or, equivalently
by `scope`, in the comoving shell test (`hoop`). -/
abbrev hoop : Shell 2 := z.shell 0 ⊤
abbrev glass : Lens := ⟨G, z.y, z.cost, z.d, j.m⟩

/-- Unit boundedness with a small time derivative in comoving
coordinates. Used on phases and weights. -/
abbrev pulse (f : ℋ (Lane ℝ)) := z.Phase (0 : ℋ (X 2)) ⊤ (f ∘ pair)

lemma scope {f : ℋ (Lane E)} {s : ℋ ℝ} :
    z.glass.Hit f s ↔ z.hoop.At ⊤ (f ∘ pair) s :=
  sym_pair.trans (z.conv (f := f ∘ pair) (M := ⊤))

lemma cost_one {ι : Type} (i : ι ⊕ Fin 4) : G.Dom (1 : ℋ ℝ) (Sum.elim 1 z.cost i) :=
  match i with
  | .inl _ => .refl
  | .inr i => z.one_cost i

lemma phase_unit {f} (hp : z.pulse f) : z.glass.Hit f 1 :=
  z.scope.mpr hp.all

lemma costs {z : Center j G} (ha : z.Active) {r : ℝ} {f : ℋ (Pt → E)} :
    G.Sym ⊤ f z.y (j.cost z.y) (j.ρ z.y ^ r) ↔ G.Sym ⊤ f z.y z.cost (z.d ^ r) := by
  evrw [z.cost_eq ha, z.depth_eq ha]
  rfl

end Center

local notation "β" => Job.Venue.bonus c
local notation "N" => order c

/-- Budget for high-order waves and cusps. -/
structure Headroom (j : Job c) : Prop where
  early : j.m ≤ j.m + β
  tiny : j.m + β - 1 ≤ j.m
  fast : j.m + β - 1 ≤ N - 1
  late : N - 1 ≤ 2 * (j.m - 2)
  slack : N - 1 ≤ j.m + c.α * c.D / 20
  solid : 2 < j.m

omit [c.Ready] in
lemma Headroom.metric (h : Headroom j) : j.m ≤ N := by linarith only [h.fast, h.early]

lemma Center.room (z : Center j G) : Headroom j := by
  rcases (Center.budgets z.g).2.2 with ⟨h₁, h₂⟩
  have s : 10 ≤ j.m ∧ c.α * c.D / 20 ≤ j.m - 10 := Petal.slack_m (T := z.hoop) z.cradle
  have h : β ≤ 1 := by unfold Job.Venue.bonus Source.Config.α; field_simp; linarith only
  have u : j.m ≤ j.m + β := le_add_of_nonneg_right (by
    unfold Job.Venue.bonus Source.Config.α
    positivity)
  exact ⟨u, by linarith only [h], by linarith only [h₁], by linarith only [s, h₂],
    by linarith only [h₂], by linarith only [s]⟩

/-- The slow wave through a given tick; test at one centered shell. -/
structure Mast (z : Center j G) (I : Set ℝ) (b : ℋ (Logbook c)) (tick : Tick) : Prop extends
    Sustain j G I b tick where
  active : z.Active
  time : Ev (z.t ∈ I)

/-! ### Wave estimates via lab components -/

/-- Size and wave estimate together. The latter corresponds to
a depth cost like one vertical derivative on order `n` instead of
the naive two derivatives on order `m`. -/
structure Charged (z : Center j G) (b : ℋ (Logbook c)) (n : ℝ)
    (f : ℋ (Lane (Ten ℝ))) : Prop where
  size : z.glass.Hit f (z.d ^ j.m)
  wave : z.glass.Hit ((b.pedal j).L f) (z.d ^ (n - 1))

variable {z : Center j G} {n : ℝ} {f g : ℋ (Lane (Ten ℝ))}

omit [c.Ready] in
lemma Charged.add (hf : Charged z b n f) (hg : Charged z b n g) :
    Charged z b n (f+g) := by
  refine ⟨hf.size.add hg.size, (hf.wave.add hg.wave).congr ?_⟩
  evt [hf.size.slice, hg.size.slice] with hf hg
  filter_upwards [hf, hg] with u hf hg
  exact Frozen.linF_apply_add _ _ hf hg

namespace Mast
open scoped Dominance
variable {tick : Tick} (h : Mast z I b tick)
include h

lemma point : Point j z.y :=
  .of_band z.g (Ev.and_iff.mpr ⟨z.strip h.active, z.punct⟩)

lemma calyx : Calyx j G 0 ⊤ (b.cross j) z.t :=
  h.toScore.calyx h.time

lemma cribs : z.hoop.Cribs (b.desk j) (b.mast j) :=
  h.calyx.cribs z.g z.cradle

omit h in
lemma fiber_time (x : Pt) : ContinuousAt (fun u : X 2 × Pt => (u.1, u.2 0)) (0, x) :=
  continuousAt_fst.prodMk ((continuous_apply _).continuousAt.comp continuousAt_snd)

/-- Hypotheses for frame covariance hold on a germ. -/
lemma clothed :
    Ev (∀ᶠ u : X 2 × Pt in 𝓝 (0, z.y),
      (b.desk j u.1).Clothed (b.mast j u.1) u.2) := by
  have hr : Ride G 0 ⊤ (fun q => (b.desk j q).pose) (z.y 0) := h.calyx.ride
  have hc := h.cribs
  have hu := (hc.fields z.y z.hoop.on_y).sym [] (Nat.zero_le _)
  have ht := hc.temporal z.y z.hoop.on_y
  have hb := (Petal.host z.g).settings.base
  evt [hr.sym.uc 3 le_top, hr.phi.uc 1 le_top, hr.valid_germ, hu.uc 2 le_top, ht.mem,
    tube_on z.cradle z.hoop.on_y] with mp cp hv bg tempor ty
  have ca : CAt 1 j.base.par.base.a ((b.desk j 0).phi z.y) :=
    (ER.Ports.base_a hb (Petal.chart_tube ty hv.self_of_nhds)).lower le_top
  filter_upwards [(fiber_time _).eventually mp.ev_nat, hv, cp.continuousAt.eventually ca.ev_nat,
    bg.ev_nat, bg.continuousAt.eventually (timed_open.mem_nhds tempor)] with _ mp hv ca bg bt
  exact ⟨slice_c mp, hv, ca, slice_c bg, bt⟩

/-- Estimate the linearized wave via lab components. -/
lemma dress {a : ℋ (X 2 → TenF)}
    (ha : z.hoop.At ⊤ a (z.d ^ j.m))
    (hf : Ev (∀ᶠ u : X 2 × Pt in 𝓝 (0, z.y),
      f (pair u.1) u.2 = (b.desk j u.1).reclad u.2 (a u.1 u.2)))
    (hl : z.hoop.At ⊤ (fun p => (b.desk j p).linF (b.mast j p) (a p)) (z.d ^ (n - 1))) :
    Charged z b n f := by
  have hr : Ride G 0 ⊤ (fun q => (b.desk j q).pose) (z.y 0) := h.calyx.ride
  have hu := z.conv.mpr ha
  have hj := hr.jac_phi.cost z.cost_one
  refine ⟨sym_pair.mpr ((carry hu hj).congr hf),
    sym_pair.mpr ((carry (z.conv.mpr hl) hj).congr ?_)⟩
  evt [h.clothed, hu.uc 2 le_top, hf] with hc hu hf
  -- Use frame covariance, after identifying metric and field
  -- with their lab versions transformed back at this event.
  filter_upwards [hu.ev_nat, (hc.and hf).eventually_nhds] with ⟨p, x⟩ hu co
  have germ := (continuousAt_const.prodMk (continuousAt_id' x)).eventually co
  have ax := germ.self_of_nhds.1.change_frame (slice_c hu)
  refine (Frozen.linF_congr_at ?_ rfl (germ.mono fun _ e => e.2)).trans ax
  filter_upwards [germ] with y e
  rw [Logbook.mast, playG e.1.valid]
  exact (inverseAL (e.1.pose.of_le (by decide)) e.1.valid _).symm

/-- Even without cancellation we lose only one order. -/
lemma basic (hn : j.m ≤ n) (hf : z.glass.Hit f (z.d ^ n)) : Charged z b n f := by
  have u := (z.lab_iff h.calyx).mpr (z.scope.mp hf)
  refine h.dress (Sym.mono u (z.power hn)) ?_ (Sym.mono (h.cribs.linF z.cradle .refl u) ?_)
  · evt [h.clothed] with hc
    filter_upwards [hc] with y hc
    exact (inverseAL (hc.pose.of_le (by decide)) hc.valid _).symm
  change G.Dom (z.d ^ n * 1 ^ 2 / z.d) (z.d ^ (n - 1))
  dominance only [z.pos]

lemma plays : z.hoop.Plays j.root.L (fun p => (b.cross j p).profile) := by
  refine ⟨⟨j.box, z.g.stage _, ?_⟩, fun y => ?_⟩
  · evt [h.card] with hc
    filter_upwards with p
    exact hc.high_covered _
  · change G.Sym _ _ _ (Sum.elim 1 1) _ _
    simp only [Sum.elim_one_one, Logbook.cross, Logbook.high_profile]
    exact pair_one (h.toScore.profile (Ev.all (by simp)) y)

lemma cusp : Charged z b N (fun p => (b.high j p).cusp j) := by
  have q := h.cribs.quiet z.cradle z.lit h.plays
  have u := h.cribs.cusp z.cradle z.lit h.plays
  have hr : ∀ [Cur], z.hoop.R = 1 := rfl
  simp only [hr, one_pow, one_mul] at u q
  refine h.dress u ?_ (Sym.mono q (z.power z.room.slack))
  evt []
  filter_upwards with x
  exact playC ..

lemma overhang : Charged z b N (b.overhang j tick) := by
  refine h.basic z.room.metric (step_order fun t l => (Center.costs h.active).mp ?_)
  exact h.tick_gap (h.sings.mono fun a _ e => a _ (e.trans l)) (h.laid t l) h.time h.point

/-- The slow correction: size and strong wave estimate. -/
lemma swell : Charged z b N (b.swell j tick) :=
  h.cusp.add h.overhang

end Mast

/-! ### Feeding the Taylor test -/

/-- Fly a wave ribbon on the trimmed background. -/
def Logbook.flag (b : Logbook c) (j : Job c) (tick : Tick)
    (φ : Lane ℝ) (a : ℕ → ℝ → Lane (Ten ℝ)) : Band.Ribbon :=
  ⟨b.pedal j, b.swell j tick, φ, a⟩

namespace Mast
open scoped ER.PolyRel.Tactic
variable {tick : Tick} (h : Mast z I b tick)
    {φ : ℋ (Lane ℝ)}
include h

lemma test {a : ℋ (ℕ → ℝ → Lane (Ten ℝ))}
    (hp : z.glass.Hit φ 1)
    (ha : ∀ n θ, z.glass.Hit (a n θ) (z.d ^ j.m)) :
    Test z.glass (b.flag j tick φ a) := by
  obtain ⟨r, _, hr⟩ := h.toScore.ground.collar zero_lt_one
  refine ⟨⟨z.pos, z.cold, ?_, z.room.solid⟩, ⟨?_,
    h.toScore.safe (x := z.y) h.time hr (disk z.near hr.pos)⟩, h.swell.size, ha, hp⟩
  · intro i
    change G.Dom (z.cost i) z.d⁻¹
    evrw [← z.cost_eq h.active, ← z.depth_eq h.active]
    refine .of_le ?_
    evt [h.point.cost_spec i] with hc
    rw [Real.norm_of_nonneg (le_trans zero_le_one hc.1)]
    exact hc.2.trans (le_abs_self _)
  · have u := h.toScore.pedal (x := z.y) h.time (tube_on z.cradle z.hoop.on_y)
    exact u.cost z.cost_one

/-- Weighted eikonal bound. Uses centered cancellation on the
`zz` coefficient; see `Center.eik` for the estimate before
multiplication by the determinant. -/
lemma eik (hp : z.pulse φ) (a : ℋ (ℕ → ℝ → Lane (Ten ℝ))) :
    z.glass.Hit (b.flag j tick φ a).plot.eik (z.d ^ (β - 1)) := by
  have ht := h.test (a := 0) (z.phase_unit hp) (fun _ _ => Sym.zero)
  have m : z.glass.Hit (b.plank j tick - (b.pedal j).g) (z.d ^ j.m) := by
    simp only [Logbook.plank, add_sub_cancel_left]
    exact h.swell.size
  have u : z.glass.Hit (fun p x => Raw.quad (invTen (b.plank j tick p x)) (grad4 (φ p) x))
      (z.d ^ (β - 1)) :=
    z.scope.mpr (z.eik (f := b.plank j tick ∘ pair) h.calyx (z.scope.mp m) hp)
  have det : COn ⊤ (fun v => Raw.det v.1) bothMet := by intro x _; polysmooth
  have hd : z.glass.Hit (fun p x => Raw.det (b.plank j tick p x)) 1 :=
    (ht.both 0).post det
  refine (hd.prefixed u).congr ?_
  evt [(ht.both 0).germ open_both] with hc
  filter_upwards [hc] with w hw
  have ht : Temp (b.plank j tick w.1 w.2) := hw.1
  change Raw.quad (Raw.adj (b.plank j tick w.1 w.2)) (grad4 (φ w.1) w.2) = _
  rw [Raw.adj_eq (invTen_isInv_temporal ht)]
  simp only [smul_eq_mul, Raw.quad, Raw.bil, Finset.mul_sum, ← mul_assoc]
  rfl

end Mast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

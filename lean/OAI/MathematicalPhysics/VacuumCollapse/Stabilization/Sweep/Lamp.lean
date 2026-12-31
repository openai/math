module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.Outbound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.Chamber
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Launch
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Carrier
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# From rays to periodic probes

This is the end of the Sweep construction (`Layout.make`). The present file
builds and matches the physical Cartesian probes.

## Proof guide for Sweep

This part of IV implements periodic summation in the four-wave packet
method (compare in particular "Decaying packet and periodic sum", label
iv:Mb2.3, and separation as in iv:Mc2.2 of the manuscript). Sweep is not
a general Schwartz packet theorem. We use complex Gaussian beams
(single polarization targets), a long-time cutoff, exact supports and
an exact overlap where we can switch between physical and chamber
probes. We also provide adjoint waves with the **same phase**, for
duality calculations instead of directly constructing a triple emission
parametrix.

Input:

* `Layout`: periodic chamber background and four legs per event;
  ray bounds in physical and chamber coordinates, with clearance. By
  "different legs" we mean **different Fin 4 indices**, at the same or
  different events (no separation required across different events at
  the same leg index).
* `Beam.RawAPI`: local high-order beam construction before cutting or
  periodizing, for a polarization target per leg.

Output: a geometric `Stage`, and `Usable` describing all the experiments
available on that fixed stage. Specifically (`Outbound`), for the
given targets:

* Real base packets on the chamber and matching physical probes.
  High-order accuracy includes gauge residual on the working part of
  the chamber and gravitational residual on the required physical
  region.
* The ability to get chamber packets for nearby differential operators
  (`Prepared`, `Fired`). They *literally agree* with the base packets
  in the past region of interest (below 0.130).
* For such a forward wave, the ability to send the adjoint wave when a
  decaying source amplitude coming from a differential operator applied
  to the forward wave is prescribed.

Each shifted forward or matched adjoint beam comes with both its
global field and its raw beam profile. This is crucial at a crossing
(amplitude and shape; `Packet` includes the exact profile on the event
ball), as well as along the ray (transport for pairing identities).

The wavelength is `r` (`Fixed` zoom). "Slow" bounds allow subpower loss
(`subp`), "fast" allow polynomial loss. Negligible means gaining
*all* powers. Bounds or gains on jets are for every fixed finite order,
not simultaneously at an ordinary index. The cutoff horizon `T` is a
slow loss, but so large that `exp(-T)` is negligible.

### Geometry (`Routing`)

Chamber coordinates x, time t, map via `ofF` to physical coordinates
with time q. Deep enough in the entrance we have q = exp(t). We use
`depth`, the local chamber radius `radF`, and also its torus version.
Numbers help keep track of nested regions; e.g.:

* chamber tube lies in the hall with depth > 0.126;
* (0.1275, 0.128) is the exact matching collar; chamber residual tests
  use torus depth ≥ 0.1275;
* shifted packets must agree with base packets below 0.130;
* clashes of different legs in the chamber are confined above 0.138.

Progress and buffers are stated on center curves; `Routing` translates
to tube estimates. For example, entry gates are passed before the
matching collar (`Track.gate`). For compatibility of operator
shifts, the ray construction wants smallness through just after a pass
time, while the operators only have to agree exactly below 0.130.
The depth reached around the pass can be slightly larger than 0.130.
Flatness gives the required all-orders gains for their difference there
(`Track.shift`).

Hard guards for chamber waves are simply the r^0.36 tubes projected to
the periodic quotient. We also specify cores, of radius r^0.498, off of
which the waves must be negligible in all derivatives. The event ball,
radius r^0.45, lies in the hard guard and is large compared to the core
width. Collisions after periodizing (`Layout.collision`, `clash`)
reduce via chart and tube bounds to clearance: different legs cannot
meet except near a common event with the expected translation. This
rules out collisions of physical waves from different legs in the
outer region, and near a chamber crossing it even prevents overlap
of a leg with its own other sheets, by comparison with a second leg
(`alone`). We don't need a global embedding of each tube.

### Cutoffs and chamber calculation (`Chamber`)

We write E = exp(iφ/r) where φ is the complex phase. A single raw
beam is E A, amplitude A slow with decay. Cut A by:

1. a screen in Im φ at r^0.8. This suffices to localize to a narrower
   tube, and costs nothing: by positivity and Gaussian bounds, E and
   all jets are negligible in and beyond this transition;
2. a temporal cutoff at q of order exp(T), where amplitude decay makes
   the wave negligible;
3. turn-on at the entrance, between gates.

Using Im φ and q means that 1 and 2 will match exactly in physical and
chamber coordinates. In particular 2 costs little in chamber
derivatives even when q is very large (it is a fixed profile in t-T).
We need no accuracy of the chamber residual during 3.

Chamber waves are twice real part, periodized. The `wrap` sum in the
ambient space can always be performed on a finite set at the level of
germs; that set costs at most a slow factor. Thus:

* sharp derivative estimates (one r⁻¹ per differentiation up to
  slow losses) pass to periodized waves;
* raw residual estimates pass (`Relay` formalism). All operators in
  this step are local differential operators with periodic
  coefficients. Applying an operator to the periodization corresponds
  to applying it to each sheet separately. In each sheet of interest,
  either we have negligible jets (also for the sources, when matching
  an inhomogeneous equation), or the cutoffs are identically one on a
  neighborhood, so we can use the raw estimates directly after
  remodulating.

### Weak smallness (`Wave`)

Chamber waves are faint: testing against periodic fields with slow jets
(or polynomial multiples) gives negligible integrals. This will help
downstream with the nonlocal terms.

The nonstationary-phase argument (`Pulsed.faint`) uses a weighted
amplitude condition suited to the cutoff beam: all derivatives are slow
up to a given factor and times 1/|E| (no derivatives on this weight).
This absorbs even fast cutoff derivatives in the tails. Write A here
for the already cut, supported amplitude. Use d = i ∂φ,
v = conj(d)/|d|², to write

    E A = r ∑j (∂j(E vj A) - E ∂j(vj A)).

Here the raw phase bounds give nonstationarity throughout the tube,
so v has slow jets. Thus all new amplitudes still obey the same
condition, and the identity carries over to periodizations.
Integrating by parts on one period brick and iterating gives arbitrary
powers of r.

This argument also supplies a local tool (`LocalProof`) later useful
at quartet crossings.

### Physical waves (here)

There is also a physical raw beam (Cartesian spacetime). We splice its
amplitude to the decoded raw chamber amplitude at the first gate,
cutting with 1 and 2 but not 3 (use 2 with both signs of q). The
overlap for splicing, near points that matter (`live`), is justified
by `Track.project`. Exact agreement before that gate from the raw
construction means we can just switch formulas, avoiding any cutoff
derivative. On either side we have amplitude decay and vacuum residual
estimates for the uncut formula. In physical cylindrical grades, the
resulting field has the required jet bounds and negligible gravitational
residual.

Sum discrete dilates to get a global field (`replay` from the
SmoothBranching argument). This works similarly to chamber
periodization: here the number of overlapping sheets is controlled by
log-radius instead. Again local estimates sum with slow loss.

Finally, throughout the matching collar we have exact correspondence
of cut physical and chamber fields sheet by sheet. This is true before
either sum, and persists because chamber spatial copies cannot
interfere there, temporal shifts correspond to dilations, and the
linear map decoding a chamber perturbation to a Cartesian perturbation
is unchanged by these shifts.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set Filter
open SmoothBranching.Cyl SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Beam
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "P4" => V 4

open SmoothBranching.Render
open Real (exp log)

/-- Data for one packet. `A` is the chamber amplitude; `H` is the
incoming physical amplitude before splicing. -/
structure Lamp where
  p : ℕ
  g : Fabric
  B : BackgroundE
  avoid : Set P4
  l : Lane
  d : BeamPath
  φ : P4 → ℂ
  A : CField
  ψ : P4 → ℂ
  H : CField

namespace Lamp

variable (c : Lamp)

abbrev P := shift c.p

abbrev road (r : ℝ) := c.d.tube (width r)

/-- Splice. At live points at or beyond the gate, this is given by the
second branch as a germ. -/
def spliced : CField :=
  fun y => if y 0 < exp c.l.gate₁ then c.H y else c.B.away c.A y

def cut (r T : ℝ) : CField :=
  fun y => screen r (c.ψ y) • taper T (y 0) • c.spliced y

open Classical in
def flare (r T : ℝ) : CField :=
  fun y => if y ∈ c.road r then osc r c.ψ (c.cut r T) y else 0

def live (r T : ℝ) : Set P4 :=
  {y | y ∈ c.road r ∧ |y 0| ≤ 2 * exp T ∧ |(c.ψ y).im| ≤ 2 * r ^ (0.8 : ℝ)}

theorem live_support {r T : ℝ} (hr : 0 < r) :
    Function.support (c.flare r T) ⊆ c.live r T := by
  intro y hn
  change c.flare r T y ≠ 0 at hn
  unfold flare at hn
  split at hn
  · next hy =>
    simp only [osc, cut] at hn
    refine ⟨hy, le_of_not_gt fun gt => hn ?_, le_of_not_gt fun gt => hn ?_⟩
    · simp [taper_off gt.le]
    · simp [screen_off hr gt.le]
  · exact (hn rfl).elim

end Lamp

structure Lit [Zoom] (c : Hy Lamp) : Prop where
  track : Track c.p c.g c.B c.avoid c.l c.d
  bridge : Bridge c.B c.l c.d c.φ c.A c.ψ c.H
  trace_good : Traced c.B c.P c.l c.φ c.A
  body : Mild c.P (Ground.curry c.B.u)
  clock : Ev (0 < c.p)
  echo : Ev (Echo c.p c.g)

/-! ## The live set

This guard contains even the topological support and is narrow enough
to switch between charts.
-/

namespace Lit
open SmoothBranching.Extensions
open scoped Stabilization.Branching.Rig.Probe.Gaussian.BJ

variable [Zoom] {c : Hy Lamp} {y : Hy P4} (h : Lit c)
include h

theorem road_cont : Ev (∀ y : P4, y 0 ∈ c.d.interval →
    ContinuousAt (ctrP c.d) y) := by
  filter_upwards [h.track.physical.through] with i through y hy
  have cent : ContinuousAt c.d.center (y 0) :=
    continuousAt_id.tx (through _ hy).lives.deriv.continuousAt.fst
  exact cent.comp (f := fun y : P4 => y 0) (continuous_apply 0).continuousAt

theorem road_rad_pos : Ev (∀ y : P4, y 0 ∈ c.d.interval →
    0 < rad (ctrP c.d y)) :=
  h.track.physical.through.mono fun e _ hy => rad_pos_iff.mpr (e _ hy).finish

theorem road_open : Ev (IsOpen (c.road r)) := by
  filter_upwards [h.road_cont] with i cont
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  exact inter_mem ((continuous_apply 0).continuousAt (isOpen_Ioo.mem_nhds hy.1))
    ((continuousAt_id.dist (cont y hy.1)).eventually_lt (continuousAt_const.mul
      (continuous_rad.continuousAt.comp (cont y hy.1))) hy.2)

theorem im_pos (hy : Ev (y ∈ c.road r)) : Ev (0 ≤ (c.ψ y).im) :=
  (h.bridge.phase.pos.and hy).mono fun e => e.1 _ e.2

variable [Zoom.Early]

theorem ψ_cont : Ev (∀ y ∈ c.road r, ContinuousAt c.ψ y) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hy =>
    ((h.bridge.phase.slow hy).cd (.one (road_X hy)) 0).mono ContDiffAt.continuousAt

theorem narrow : Ev (c.live r T ⊆ c.d.tube (r ^ (0.38 : ℝ))) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have hm := hy.left
  refine (hm.mono And.left).and ?_
  have eq := road_rad hm
  have pos : Ev (0 < rad (c.d.center (y 0))) :=
    (h.road_rad_pos.and hm).mono fun e => e.1 _ e.2.1
  unfold ctrP at eq
  ugrow [eq, pos, pitch, hy.right.right, h.bridge.phase.lower hm]

theorem live_closed : Ev (IsClosed (c.live r T)) := by
  have lt : Ev (r ^ (0.38 : ℝ) < width r) := by unfold width; ugrow [pitch]
  have t : Ev (1 < T) := by ugrow [T_tick]
  filter_upwards [lt, t, h.track.extent, h.narrow, h.road_cont, h.road_rad_pos, h.ψ_cont]
    with i lt t ext narrow cont pos cψ
  let S := {y : P4 | |y 0| ≤ 2 * exp T}
  have int {y} (hs : y ∈ S) : y 0 ∈ c.d.interval := by
    have b := (taper_limit t).trans (Real.exp_lt_exp.mpr (show 2 * T < 4 * T by linarith))
    rw [BeamPath.interval, ext.1, ext.2]
    exact abs_lt.mp ((show |y 0| ≤ _ from hs).trans_lt b)
  let K := {y ∈ S | dist y (ctrP c.d y) ≤ r ^ (0.38 : ℝ) * rad (ctrP c.d y)}
  have sk : IsClosed K :=
    (isClosed_le (continuous_apply _).abs continuous_const).isClosed_le
      (fun y hy => ContinuousAt.continuousWithinAt (continuousAt_id.dist (cont y (int hy))))
      (continuousOn_const.mul (continuous_rad.comp_continuousOn
        (fun y hy => (cont y (int hy)).continuousWithinAt)))
  have sub : K ⊆ c.road r := fun y hy =>
    ⟨int hy.1, hy.2.trans_lt (mul_lt_mul_of_pos_right lt (pos y (int hy.1)))⟩
  have eq : c.live r T = {y ∈ K | |(c.ψ y).im| ≤ 2 * r ^ (0.8 : ℝ)} :=
    Subset.antisymm
      (fun _ hy => ⟨⟨hy.2.1, (narrow hy).2.le⟩, hy.2.2⟩)
      (fun _ hy => ⟨sub hy.1, hy.1.1, hy.2⟩)
  rw [eq]
  exact sk.isClosed_le
    (Complex.continuous_im.comp_continuousOn
      (fun y hy => (cψ y (sub hy)).continuousWithinAt)).abs continuousOn_const

theorem support :
    Ev (tsupport (c.flare r T) ⊆ c.live r T) :=
  (h.live_closed.and r_pos).mono fun e => closure_minimal (c.live_support e.2) e.1

/-! ## Splicing -/

theorem chart_mem (hy : Ev (y ∈ c.live r T))
    (hg : Ev (exp c.l.gate₁ ≤ y 0)) :
    Ev (y ∈ domD ∧ toF y ∈ c.l.tube r) := by
  have t : Ev (1 < T) := by ugrow [T_tick]
  have int : Ev (log (y 0) ∈ c.l.interval ∧ y 0 = exp (log (y 0))) := by
    filter_upwards [t, h.track.base.times, hy, hg] with i t times hy hg
    have pos := (Real.exp_pos _).trans_le hg
    exact ⟨⟨times.1.trans_le ((Real.le_log_iff_exp_le pos).mpr hg),
      ((Real.log_lt_iff_lt_exp pos).mpr
        (((le_abs_self _).trans hy.2.1).trans_lt (taper_limit t))).trans times.2.2.2.2.2.2⟩,
      (Real.exp_log pos).symm⟩
  exact (h.track.project ((h.narrow.and hy).mono fun e => e.1 e.2) int.left int.right).mono
    fun e => ⟨e.1, e.2.2⟩

theorem chart_time (hm : Ev (y ∈ domD ∧ toF y ∈ c.l.tube r)) :
    Ev (y 0 = exp (toF y 0)) := by
  filter_upwards [hm.left, h.track.ofF_zero hm.right] with i hm e
  rwa [ofF_toF hm] at e

omit [Zoom.Early] in
theorem chart_germ (hm : Ev (y ∈ domD ∧ toF y ∈ c.l.tube r)) :
    Ev (∀ᶠ z in 𝓝 y, z ∈ domD ∧ toF z ∈ c.l.tube r) := by
  filter_upwards [hm, h.track.base.isOpen] with i hm op
  exact inter_mem (isOpen_domD.mem_nhds hm.1)
    ((contDiffAt_toF hm.1).continuousAt (op.mem_nhds hm.2))

omit h [Zoom] [Zoom.Early] in
theorem splice_early (hg : Ev (y 0 < exp c.l.gate₁)) :
    Ev (c.spliced =ᶠ[𝓝 y] c.H) := by
  filter_upwards [hg] with i hg
  filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds hg)] with z hz
  exact ite_eq_left hz

theorem splice_chart (hm : Ev (y ∈ domD ∧ toF y ∈ c.l.tube r)) :
    Ev (c.spliced =ᶠ[𝓝 y] c.B.away c.A) := by
  have t : Ev (∀ z, (z ∈ domD ∧ toF z ∈ c.l.tube r) → z 0 = exp (toF z 0)) :=
    ev_forall.mpr fun _ => ev_imp.mpr h.chart_time
  filter_upwards [h.chart_germ hm, h.bridge.early, t] with i germ early t
  filter_upwards [germ] with z hz
  simp only [Lamp.spliced, t z hz, Real.exp_lt_exp]
  split
  · next lt => simpa only [ofF_toF hz.1] using (early _ hz.2 lt).symm
  · rfl

open Classical in
theorem cases_splice (hy : Ev (y ∈ c.live r T)) :
    Ev (c.spliced =ᶠ[𝓝 y] c.H) ∨ Ev (y ∈ domD ∧ toF y ∈ c.l.tube r) :=
  if early : Ev (y 0 < exp c.l.gate₁) then .inl (splice_early early)
  else .inr (h.chart_mem hy ((ev_not.mpr early).mono not_lt.mp))

theorem spliced_chart_grade (hm : Ev (y ∈ domD ∧ toF y ∈ c.l.tube r)) :
    Grade 1 (decay (toF y 0)) c.spliced y := by
  refine Grade.congr ?_ (h.splice_chart hm)
  refine (h.bridge.away_amp hm.right).jet.congr ?_
  exact hm.left.mono fun m => by rw [ofF_toF m]

theorem spliced_grade (hy : Ev (y ∈ c.live r T)) :
    Grade 1 1 c.spliced y := by
  rcases h.cases_splice hy with e | m
  · exact ((h.bridge.amp hy.left).congr e).mono (by ugrow [h.track.radius hy.left])
  · exact (h.spliced_chart_grade m).mono (h.track.base.decay_bound m.right.left)

theorem spliced_tail (hy : Ev (y ∈ c.live r T)) (far : Ev (exp T ≤ |y 0|)) :
    TinyJet c.spliced y := by
  intro n
  rcases h.cases_splice hy with e | m
  · exact ((h.bridge.amp hy.left).congr e).mono
      (by ugrow [h.track.radius hy.left, far, attic_tick,
        show Ev ((exp T)⁻¹ < r ^ n) from by simpa using floor_tail n])
  · refine (h.spliced_chart_grade m).mono (decay_tail ?_ n)
    filter_upwards [far, h.chart_time m] with i far t
    rwa [t, Real.abs_exp, Real.exp_le_exp] at far

omit h [Zoom] [Zoom.Early] in
theorem grav_osc_congr {r : ℝ} {g : Fabric} {ψ : P4 → ℂ} {u v : CField} {y : P4}
    (e : u =ᶠ[𝓝 y] v) :
    gravC g (osc r ψ u) =ᶠ[𝓝 y] gravC g (osc r ψ v) :=
  e.eventuallyEq_nhds.mono fun _ e =>
    gravC_congr g (e.mono fun _ e => by rw [osc, osc, e])

theorem spliced_vacuum (hy : Ev (y ∈ c.live r T)) :
    TinyJet (gravC c.d.g (osc r c.ψ c.spliced)) y := by
  have tiny := (h.bridge.vacuum hy.left).wave (h.bridge.phase.slow hy.left)
    (road_X hy.left) (h.im_pos hy.left)
  refine tiny.congr ?_
  change Ev (gravC _ _ =ᶠ[𝓝 y] osc _ _ _)
  simp only [undo]
  rcases h.cases_splice hy with e | m
  · exact e.mono fun e => grav_osc_congr e
  · filter_upwards [h.splice_chart m, h.chart_germ m, h.bridge.away_vacuum]
      with i e hm vac
    exact (grav_osc_congr e).trans (hm.mono fun z hz => by
      simpa only [ofF_toF hz.1] using vac _ hz.2)

/-! ## Estimates through the cutoffs -/

theorem screen_grade (hy : Ev (y ∈ c.live r T)) :
    Grade r 1 (fun y => screen r (c.ψ y)) y := by
  have x := road_X hy.left
  have im : Grade r (r ^ (0.8 : ℝ)) (fun y => (c.ψ y).im) y :=
    ((h.bridge.phase.slow hy.left).map Complex.imCLM).gain
      (.one x) (.r_small x) (by ugrow [pitch]) (B := r ^ (0.8 : ℝ))
      (by ugrow [pitch])
      (show ‖(c.ψ y).im‖ ≲[subp] _ from by ugrow [hy.right.right])
  have ratio : Grade r 1 (fun y => (c.ψ y).im / r ^ (0.8 : ℝ)) y := by
    bjet [im]
  exact ratio.post (cap_jet _)

theorem taper_grade (hy : Ev (y ∈ c.live r T)) :
    Grade r 1 (fun y => taper T (y 0)) y := by
  have s := Scale.r_small (road_X hy.left)
  have ratio : Grade r 1 (fun y => y 0 / exp T) y := by
    bjet [s.grade_id, h.track.radius hy.left, hy.right.left, attic_tick]
  exact ratio.post (cap_jet _)

theorem cut_grade (hy : Ev (y ∈ c.live r T)) {M : Hy ℝ} (sp : Grade 1 M c.spliced y) :
    Grade r M (c.cut r T) y := by
  unfold Lamp.cut
  bjet [sp.shrink (.one (road_X hy.left)) (show r ≲[subp] 1 by ugrow [pitch]),
    h.screen_grade hy, h.taper_grade hy]

omit [Zoom.Early] in
theorem germ (hy : Ev (y ∈ c.live r T)) :
    Ev (c.flare r T =ᶠ[𝓝 y] osc r c.ψ (c.cut r T)) := by
  filter_upwards [hy, h.road_open] with i hy op
  exact (op.eventually_mem hy.1).mono fun _ hz => ite_eq_left hz

theorem off (hy : ¬ Ev (y ∈ c.live r T)) :
    Ev (c.flare r T =ᶠ[𝓝 y] 0) := by
  filter_upwards [ev_not.mpr hy, h.support] with i hy supp
  exact notMem_tsupport_iff_eventuallyEq.mp (mt (@supp _) hy)

theorem osc_grade (hy : Ev (y ∈ c.live r T)) {M : Hy ℝ} (sp : Grade 1 M c.spliced y) :
    Grade r M (c.flare r T) y :=
  (grade_wave (h.bridge.phase.slow hy.left) (road_X hy.left) (h.im_pos hy.left)
    (h.cut_grade hy sp)).congr (h.germ hy)

theorem flare_grade (y : Hy P4) : Grade r 1 (c.flare r T) y := by
  by_cases hy : Ev (y ∈ c.live r T)
  · exact h.osc_grade hy (h.spliced_grade hy)
  · exact .of_zero (h.off hy)

theorem dichotomy (y : Hy P4) :
    TinyJet (c.flare r T) y ∨
    Ev (y ∈ c.live r T) ∧ Ev (c.flare r T =ᶠ[𝓝 y] osc r c.ψ c.spliced) := by
  by_cases hy : Ev (y ∈ c.live r T)
  swap; · exact .inl (.of_zero (h.off hy))
  have x := road_X hy.left
  by_cases near : Ev (|y 0| < exp T)
  swap
  · exact .inl (.of_r_nat x fun n =>
      h.osc_grade hy (h.spliced_tail hy ((ev_not.mpr near).mono not_lt.mp) n))
  by_cases small : Ev (|(c.ψ y).im| < r ^ (0.8 : ℝ))
  · refine .inr ⟨hy, ?_⟩
    filter_upwards [h.germ hy, near, screen_germ small
      ((hy.and h.ψ_cont).mono fun e => e.2 _ e.1.1)] with i g near scr
    refine g.trans ?_
    filter_upwards [scr, (continuous_apply 0).continuousAt.abs.eventually (gt_mem_nhds near)]
      with z scr near
    simp only [osc, Lamp.cut, scr, taper_on near.le, one_smul]
  · refine .inl (.of_r x fun p => Grade.congr ?_ (h.germ hy))
    have dark := screen_dark small
    have bound : exp (-(c.ψ y).im / r) ≲[subp] r ^ p :=
      .of_le (.of_forall (Real.exp_pos _).le) (by
        simp only [neg_div]
        exact (exp_tail (x := (c.ψ y).im / r) (by ugrow [T_tick, dark, pitch])
          (by ugrow [h.im_pos hy.left, dark, pitch]) p).mono
          fun e => e.le)
    change Grade r _ (fun z => cis r (c.ψ z) • c.cut r T z) y
    bjet [bound, (h.bridge.phase.slow hy.left).wave_factor x,
      h.cut_grade hy (h.spliced_grade hy)]

theorem flare_vacuum [Gravity.API] (hx : Ev (y ∈ X)) :
    TinyJet (gravC c.d.g (c.flare r T)) y := by
  rcases h.dichotomy y with tiny | ⟨hy, e⟩
  · exact fun n => by simpa using Carrier.grade_grav (.one hx) h.track.physical.bg (tiny n)
  · exact (h.spliced_vacuum hy).congr (e.mono fun g => g.eventuallyEq_nhds.mono
      fun _ g => gravC_congr _ g)

end Lit

/-! ## Periodizing by discrete dilations -/

namespace Lamp

variable (c : Lamp)

def song (r T : ℝ) : Fabric := fun y => twice (c.flare r T y)

def whole (r T : ℝ) : Fabric := replay c.p (c.song r T)

theorem grav_twice (g : Fabric) (v : CField) (x : P4) :
    twice (gravC g v x) = gravLin g (fun y => twice (v y)) x := by
  rw [gravC, twice_pack]
  change _ = gravLin g ((2 : ℝ) • fun y => Gaussian.realPart (v y)) x
  rw [(gravLin_linear g).smul]; rfl

end Lamp

namespace Lit

variable [Zoom] [Zoom.Early] {c : Hy Lamp} {y : Hy P4} (h : Lit c)
include h

theorem song_grade (y : Hy P4) : Grade r 1 (c.song r T) y :=
  (h.flare_grade y).map twice

theorem song_vacuum [Gravity.API] (hx : Ev (y ∈ X)) :
    TinyJet (gravLin c.g (c.song r T)) y := by
  refine ((h.flare_vacuum hx).map twice).congr ?_
  filter_upwards [h.track.fabric] with i e
  exact Eventually.of_forall fun _ => by rw [← e]; exact (Lamp.grav_twice ..).symm

theorem song_support : Ev (tsupport (c.song r T) ⊆ c.live r T) := by
  refine h.support.mono fun e => Subset.trans (closure_mono ?_) e
  exact fun y hn hz => hn (show c.song r T y = 0 by rw [Lamp.song, hz, map_zero])

theorem shelf : Shelf (c.song r T) := by
  intro y hx hy
  have m : Ev (y ∈ c.live r T) := (hy.and h.song_support).mono fun e => e.2 e.1
  unfold ell
  have g : rad y ≐[attic] 1 := by
    ugrow [h.track.radius m.left, subp_attic, m.right.left, attic_tick]
  ugrow [attic_log g, T_tick]

theorem song_cd (n : ℕ) : Ev (IsCd n (c.song r T)) := by
  have cd : Ev (∀ y ∈ X, ContDiffAt ℝ n (c.song r T) y) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hy => (h.song_grade _).cd (.r_small hy) n
  have off : ¬ Ev (0 ∈ c.live r T) := by
    intro hh
    obtain ⟨_, ne⟩ := (road_X hh.left).exists_point
    exact ne rfl
  filter_upwards [cd, h.off off] with i cd e
  exact ⟨by rw [Lamp.song, e.eq_of_nhds]; exact map_zero _, cd _⟩

theorem whole_vacuum [Gravity.API] (hx : Ev (y ∈ X)) :
    TinyJet (gravLin c.g (c.whole r T)) y :=
  h.shelf.residual h.clock (by simpa using h.song_cd 2) h.echo
    (fun _ hy => h.song_vacuum hy.left)
    (α := lat y + 1) (hx.mono fun x => ⟨x, by simp⟩)

theorem quiet (hx : Ev (y ∈ X)) (miss : Ev (∀ n : ℤ, dy (n * c.p) y ∉ c.road r)) :
    Ev (c.whole r T =ᶠ[𝓝 y] 0) := by
  apply h.shelf.quiet h.clock hx
  filter_upwards [miss, h.song_support] with i m s n hy
  exact m n (s hy).1

open Stabilization.McRepair (Phys)

omit h [Zoom.Early] in
private theorem cyl_est {δ A : Hy ℝ} {f : Hy Fabric}
    (u : Grade δ A f y) (s : Scale δ y) (n : ℕ) :
    cnorm n f y ≲[subp] A / δ ^ n := by
  have j := JetAt.comp_add_left (x := dir y) (-dir y)
    ((u.larger s n).congr_point (.of_forall (neg_add_cancel _).symm))
  simp only [smul_add, smul_neg, rad_smul_dir, add_neg_cancel_left] at j
  exact j.bound

theorem gravity [Gravity.API] (n : ℕ) (hx : Ev (y ∈ X)) :
    cnorm n (gravLin c.g (c.whole r T)) y ≺₀[poly] 1 := by
  have g := (Fixed.all_powers (x := cnorm n (gravLin c.g (c.whole r T)) y)).mpr
    (fun m => by simpa using cyl_est (h.whole_vacuum hx m) (.one hx) n)
  ugrow [g]

theorem whole_cyl (n : ℕ) (hx : Ev (y ∈ X)) :
    cnorm n (c.whole r T) y ≲[poly] 1 := by
  have u : Grade r 1 (c.whole r T) y :=
    h.shelf.grade h.clock hx (fun _ => h.song_grade _)
  have w : 1 ≲[poly] r ^ n := by simpa using Fixed.polynomial.2.pow n
  ugrow [cyl_est u (.r_small hx) n, subp_poly, w]

theorem bound (n : ℕ) : c.whole r T ≲g[poly, Phys c.p n] 1 := by
  obtain ⟨C, ok, pos, cap⟩ := poly.uniform (· ∈ X) (cnorm n (c.whole r T)) (fun _ => 1)
    (fun _ => h.whole_cyl n)
  refine ⟨C, ?_, by ugrow [ok]⟩
  filter_upwards [pos, cap, h.shelf.cd h.clock (h.song_cd n)] with i pos cap cd
  exact ⟨funext (echo_replay _ _), cd, pos.le, fun hx =>
    (le_abs_self _).trans (by simpa using cap _ hx)⟩

end Lit

/-! ## Matching

Termwise agreement in the collar before replay suffices: spatial
translates cannot interfere, the temporal shifts correspond to
dilations, and all fields appearing in the linear encoding match
exactly.
-/

def unroll (u : G) (F : Mat 4 4) : G →L[ℝ] G :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => pullMat F⁻¹ *ᵥ fderiv ℝ (Reduced.phys 0) u w
    map_add' := fun v w => by simp [Matrix.mulVec_add]
    map_smul' := fun a v => by simp [Matrix.mulVec_smul] }

theorem unroll_apply (u : G) (F : Mat 4 4) (w : G) :
    unroll u F w = pullMat F⁻¹ *ᵥ Reduced.vary 0 u w := by
  rw [← Reduced.fderiv_phys]
  rfl

theorem unroll_twice (B : BackgroundE) (x : P4) (w : Ten ℂ) (a b : ℝ) (z : ℂ) :
    twice (z • a • b • B.here x w) =
      unroll (B.u x) (frameF x) (twice (z • a • b • w)) := by
  have one : Gaussian.realPart (B.here x w) =
      unroll (B.u x) (frameF x) (Gaussian.realPart w) := by
    rw [BackgroundE.here, realPart_mulVec, unroll_apply]
    rfl
  have two : imagPart (B.here x w) =
      unroll (B.u x) (frameF x) (imagPart w) := by
    rw [BackgroundE.here, imagPart_mulVec, unroll_apply]
    rfl
  have e (v : Ten ℂ) : twice (z • v) =
      (2 : ℝ) • (z.re • Gaussian.realPart v - z.im • imagPart v) := by
    funext i
    exact congrArg ((2 : ℝ) * ·) (Complex.mul_re z (v i))
  simp only [e, map_smul, map_sub, one, two]

theorem decode_unroll (u : G) (x : P4) (w : G) :
    fderiv ℝ Reduced.decode u w = pull (mat (unroll u (frameF x) w)) (frameF x) := by
  have det : (frameF x).det ≠ 0 := frame_det .f x
  rw [Reduced.fderiv_decode, pull, ← mat_pullMat, unroll_apply, Matrix.mulVec_mulVec,
    ← pullMat_mul, inv_mul_mat det, pullMat_one, Matrix.one_mulVec, Reduced.vary,
    Reduced.theta, zero_add, map_smul]

namespace Lit

variable [Zoom] [Zoom.Early] {c : Hy Lamp} {x : Hy P4} (h : Lit c)
include h

theorem live_chart (hx : Ev (0.1275 ≤ depth x)) (hy : Ev (ofF x ∈ c.live r T)) :
    Ev (x ∈ c.l.tube r) := by
  have g : Ev (exp c.l.gate₁ ≤ ofF x 0) := by
    filter_upwards [h.track.base.times, h.track.gate hx hy.left, hx] with i times gt hx
    rw [ofF_time ((by norm_num : (0.126 : ℝ) ≤ 0.1275).trans hx)]
    exact Real.exp_le_exp.mpr (times.2.1.trans gt).le
  simpa using (h.chart_mem hy g).right

theorem unroll_sound :
    Ev (∀ x, 0.1275 ≤ depth x → c.song r T (ofF x) =
      unroll (c.B.u x) (frameF x) (sound r T c.l c.φ c.A x)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  by_cases m : Ev (x ∈ c.l.tube r)
  · have road := h.track.to_physical m
    have sp := h.splice_chart (y := ofF x) (by simpa [ofF_mem] using m)
    filter_upwards [m, road, sp, h.track.gate hx road, h.track.ofF_zero m,
      h.track.base.times, h.bridge.related] with i m road sp gt t times rel
    rw [Lamp.song, Lamp.flare, ite_eq_left road, osc, Lamp.cut, sp.eq_of_nhds,
      BackgroundE.away, toF_ofF, t, unroll_twice, sound, pulse, wave, load, ite_eq_left m,
      window, enter_on times.2.1 gt.le, one_mul, rel]
    rfl
  · filter_upwards [h.off (mt (h.live_chart hx) m), h.trace_good.supported, ev_not.mpr m]
      with i off s m
    simp only [Lamp.song, off.eq_of_nhds, (s _ m).eq_of_nhds, Pi.zero_apply, map_zero]

theorem unroll_play :
    Ev (∀ x, 0.1275 ≤ depth x → c.whole r T (ofF x) =
      unroll (c.B.u x) (frameF x) ((play r T c.P c.l c.φ c.A).uncurry x)) := by
  have incl : Ev (∀ x ∈ c.l.tube r, 0.126 ≤ depth x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun m => (h.track.tube_hall m).mono le_of_lt
  filter_upwards [incl, h.trace_good.supported, h.trace_good.box.can,
    repeatable h.body, h.unroll_sound] with i incl s can per e x hx
  let f := sound r T c.l c.φ c.A
  let L := unroll (c.B.u x) (frameF x)
  let v := fun k => L (f (vec c.P k + x))
  let ins : ℤ → WrapIndex := fun n => (n, 0)
  have inj : Function.Injective ins := fun _ _ eq => congrArg Prod.fst eq
  have sub : Function.support v ⊆ range ins := by
    intro k hn
    have m : vec c.P k + x ∈ c.l.tube r := by
      by_contra miss
      apply hn
      dsimp only [v, f]
      rw [(s _ miss).eq_of_nhds, Pi.zero_apply, map_zero]
    have hx' : 0.126 ≤ depth x := le_trans (by norm_num) hx
    exact ⟨k.1, Prod.ext rfl (slot_space hx' (incl _ m)).symm⟩
  rw [play, Ground.uncurry_curry]
  refine Eq.trans ?_ (congrFun (can.map s L) x)
  change _ = ∑' k, v k
  rw [← inj.tsum_eq sub]
  unfold Lamp.whole replay
  refine tsum_congr fun n => ?_
  have w : vec c.P (ins n) = tx (n * c.P) 0 := by simp [vec, ins, Micro.grid_zero]
  have dep : 0.1275 ≤ depth (vec c.P (ins n) + x) := by
    simpa [depth, w, sp_add] using hx
  have fr : frameF (vec c.P (ins n) + x) = frameF x := by
    rw [w, add_comm]
    exact frame_shift .f x _
  have sy : ofF (vec c.P (ins n) + x) = dy (n * c.p) (ofF x) :=
    slot_dy x c.p (k := ins n) rfl
  simp only [Ground.uncurry_curry] at per
  rw [← sy, e _ dep, fr, per]

theorem matching :
    Ev (∀ x, radF (sp x) ∈ Ioo 0.1275 0.128 →
      dmet (Ground.curry c.B.u) (play r T c.P c.l c.φ c.A) x = geP (c.whole r T) x) := by
  filter_upwards [h.unroll_play] with i e x hx
  change fderiv ℝ Reduced.decode ((Ground.curry c.B.u).uncurry x) _ =
    pull (mat (c.whole r T (ofF x))) (frameF x)
  rw [Ground.uncurry_curry, decode_unroll _ x, e x hx.1.le]

theorem guarded :
    Ev (∀ y ∈ X, (∀ n : ℤ, dy (n * c.p) y ∉ c.road r) → c.whole r T =ᶠ[𝓝 y] 0) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_imp.mpr (h.quiet hx)

theorem vanishes :
    Ev (∀ x ∈ c.avoid, c.whole r T =ᶠ[𝓝 x] 0) := by
  filter_upwards [h.guarded, h.track.avoid_subset, h.track.misses] with i g s m x hx
  exact g x (s hx) (m x hx)

end Lit

/-! ## Assembly -/

variable [Gravity.API] [RawAPI]

/-- Produce a stage for arbitrary admissible polarization targets. -/
public theorem Layout.make [Zoom] [Zoom.Early] {m : ℕ} {a : Hy (Plan m)} (h : Layout a) :
    ∃ s : Hy (Stage m), Ev (s.lane = a.lane) ∧
      Ev (s.event = a.event) ∧ Usable a.p a.P a.g a.B a.avoid s := by
  refine ⟨build a r, .of_forall rfl, .of_forall rfl, h.active, ?_⟩
  intro k hk
  choose φ A ψ H pair using fun i j =>
    RawAPI.make (h.track i j).base (h.track i j).physical (h.track i j).chart (hk i j)
  let c (i : Fin 4) (j : Fin m) : Hy Lamp :=
    ⟨a.p, a.g, a.B, a.avoid, a.lane i j, a.path i j, φ i j, A i j, ψ i j, H i j⟩
  have lit (i j) : Lit (c i j) :=
    ⟨h.track i j, (pair i j).2, h.traced (pair i j).1.phase (pair i j).1.base.amp,
      h.body, h.clock, h.echo⟩
  refine ⟨fun i j => φ i j, fun i j => play r T a.P (a.lane i j) (φ i j) (A i j),
    fun i j => (c i j).whole r T, {
    active := h.active
    prepared i j := h.prepare (pair i j).1
    matching i j := (lit i j).matching
    bound i j n := (lit i j).bound n
    disjoint_h := ?_
    gravity i j n _ hx := (lit i j).gravity n hx.left
    vanish := eventually_all.mpr fun i => eventually_all.mpr fun j => (lit i j).vanishes
  }⟩
  intro i i' ne j j'
  filter_upwards [(lit i j).guarded, (lit i' j').guarded, h.clear_outside ne j j']
    with _ gu gu' cl x hx
  by_cases hit : ∃ n : ℤ, dy (n * a.p) x ∈ (c i j).road r
  · obtain ⟨n, hn⟩ := hit
    exact .inr (gu' x hx.1 fun n' => cl x hx n n' hn)
  · exact .inl (gu x hx.1 (not_exists.mp hit))

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep

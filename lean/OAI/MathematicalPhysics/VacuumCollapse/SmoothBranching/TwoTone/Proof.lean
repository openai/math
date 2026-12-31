module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.RealizeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.BaseRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.Loop
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.ReverseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoCycling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GasPaceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cyl.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSPathCourseBridge

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing.Trial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.IVBaseTrack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.DampingPole
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ChangeFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationPlot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# From the stationary gas loop to an unprogrammed host

Combines three distinct steps:

* Geometry on vacuum metrics riding a slow cycle. Transfer from the
  stationary models: sharp pole coding, arena geometry, track tests,
  sectors, Killing witnesses. Use corrected comparison in each chamber
  and use both chambers together for the through-flight tracking argument.
* Paced periodic gas solution. We allow its period to be shorter than
  the (as yet unspecified) period of the vacuum station: while
  constructing the statistical realization we can take as many periods
  as we need. The pole/multiplier averaging and window arguments ignore
  the number of repetitions.
* Putting the limits in order: set regularity budgets; set rate
  parameters and fix the stationary loop. Now as pace slows down,
  realize each paced solution with a vacuum solution, accuracy tending
  to infinity; use kernel tests to get the rides; apply geometric
  transfer. Hence at those finite parameters a raw host exists.
  We can then instantiate this at the giant parameters.

This gives the starting site for rig placement.
Compare IV Re.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar
open Stabilization.Branching

open Set Filter Ultra Geometry
open SmoothBranching.Cyl hiding face
open Stabilization.Branching.Cyl hiding face
open Sphere Sphere.Cadence PRS PRS.Flight Stabilization.Branching.Cal Stabilization Render Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Geometry -/

private structure Concert (k n : ℕ) (θ : Turf) (l : Loop)
    (p q : Hy ℕ) (v f : Hy Fabric) (d : Hy Corr) : Prop where
  turf : θ.Valid
  high : 101 * θ.M ≤ k
  loop : l.Valid n θ.G θ.a θ.S
  pos : Ev (0 < p)
  vacuum : Ev (Vacuum.BaseRaw k p v)
  ride : Ride k p v f d l.g q

namespace Concert

variable {k n : ℕ} {θ : Turf} {l : Loop}
  {p q : Hy ℕ} {v f : Hy Fabric} {d : Hy Corr}
  (h : Concert k n θ l p q v f d)
include h

lemma large : 5 ≤ k :=
  le_trans (by upar at h.turf.tower) h.high

lemma two : 2 ≤ k := le_trans (by decide) h.large

variable [ChangeAPI]

local notation "turnD" => (fun b => ChangeFace.turned b f v d)
local notation "wire" => (fun b => backCorr Ch.i (face b f) (face b v) (turnD b))

lemma turn (b) : Ride k p (face b v) (face b f) (turnD b) (l.f b) q :=
  ChangeFace.ride_face h.ride h.two (fun u => (h.loop.bare u).cd.at_zero)
    (h.vacuum.mono fun H => H.cd.at_zero) b (h.loop.stave b).base

lemma regular (b) : Ev (ContDiffOn ℝ 3 (face b v) X) :=
  (h.turn b).cd.mono fun H => H.1.of_le (by exact_mod_cast le_trans (by decide : 3 ≤ 5) h.large)

variable [Sheet.PoleAPI] [Sheet.TransferAPI] [Sheet.GentleTransferAPI] [DiskPastAPI]

/-- Get the pole conditions; identify the cycled sheet with the one used for
reading flight labels. -/
lemma heard (b) :
    (Ev (∃ src sink κ a i, Voice θ.G θ.a θ.S p (face b v) (sheet v b) src sink κ a i ∧
       κ < Flight.cap 0 ∧ (sheet v b).Arena (shrink b v) (Cyl.shift p) radius κ)) ∧
    Cadence.Tracks q (face b v) (wire b) (sheet v b) (l.f b) (l.h b) := by
  have hk : θ.G + 3 ≤ k := le_trans (by upar at h.turf.tower) h.high
  have r := h.turn b
  obtain ⟨w, src, sink, κ, a, i, voice, tracks⟩ := (h.loop.stave b).transfer r hk
  have arena : Ev (w.Arena (shrink b v) (Cyl.shift p) radius κ) := by
    filter_upwards [r.base, h.regular b, h.pos, r.periodic, voice] with _ base cd pos echo s
    exact base.arena_resize cd pos echo s.arena
      (fun t x => (s.band t x).2.trans (by norm_num))
      (by norm_num [Sector.R]) (by norm_num [radius])
  have eq : Ev (sheet v b = w) := arena.mono canonical_sheet
  constructor
  · filter_upwards [voice, arena, eq] with _ s hw e
    rw [e]
    refine ⟨_, _, _, _, _, s, ?_, hw⟩
    have high : 1 < κ⁻¹ := by
      upar at h.turf.tower [(abs_lt.mp s.planned).1]
    simpa [Flight.cap] using one_div_lt_one_div_of_lt (by norm_num) high
  · intro τ u tick
    have seen := tracks τ u tick
    refine ⟨seen.window, ?_, ?_⟩
    · intro x hx
      refine (seen.tracks x hx).congr ?_ EventuallyEq.rfl
      filter_upwards [tendsto_fst.eventually eq] with _ hm
      rw [hm]
    · intro x hx
      refine (seen.ordinary x hx).congr ?_ EventuallyEq.rfl
      filter_upwards [tendsto_fst.eventually eq] with _ hm
      rw [hm]

lemma basic : Ev (Course.Basic 0 p v) := by
  filter_upwards [h.pos, h.vacuum, eventually_all.mpr (fun b => (h.turn b).base),
    eventually_all.mpr (fun b => (h.heard b).1)] with _ hp raw base heard
  refine ⟨hp, raw.echo, raw.cd.of_le (by exact_mod_cast h.large), base, fun b => ?_, fun b t x => ?_⟩
  · obtain ⟨_, _, _, _, _, _, small, arena⟩ := heard b
    exact ⟨_, small, arena⟩
  · obtain ⟨_, _, _, _, _, s, -⟩ := heard b
    exact (s.band t x).2.trans (by norm_num)

section
variable [Sheet.BasinAPI] [Sheet.RayAPI] [Sheet.LabelAPI] [LensAPI]

/-- Nonfocusing/label tests for the through-flight at every launch near
center. Indeed, at every tick both chambers track the *same* phase of the
stationary model. -/
lemma track (b : Bool) {y : Hy (V 3)} (hy : Near (𝓝 0) y) : Ev (Track v b y) := by
  refine track_of_windows bridge hy h.basic (fun b => wire b) ?_ ?_
  · intro b
    have swim := ((h.turn b).swim_i h.two).of_le (le_trans (by decide : 1 ≤ 2) h.two)
    exact swim.periodic_corr.and (swim.regular.mono fun hm z hz => (hm z hz).2)
  · intro t
    obtain ⟨j, s, near⟩ := near_shift_one t
    obtain ⟨u, tick⟩ := exists_tick (Cyl.shift q) (Cyl.shift j)
    have model := h.loop.bare u
    refine ⟨_, _, _, _, near, model.toBasic, model.track b, fun b => ?_⟩
    have seen := (h.heard b).2 _ _ tick
    exact ⟨seen.window, h.basic.mono (fun hh => (hh.valid b).raw), seen.tracks⟩

/-- Thus the track tests hold through some ordinary radius. Choose such a
radius for the final sector transfer. -/
lemma radius_choice : ∃ ρ ∈ Ioo (0:ℝ) l.radius, Ev (∀ b x, rad x ≤ ρ → Track v b x) := by
  obtain ⟨U, hu, works⟩ := exists_set_of_near (fun x => ∀ b, Track v b x)
    (fun _ hy => eventually_all.mpr fun b => h.track b hy)
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨ρ, hp, hr⟩ := exists_between (lt_min hε h.loop.pos)
  refine ⟨ρ, ⟨hp, (lt_min_iff.mp hr).2⟩, ?_⟩
  filter_upwards [works] with _ hw b x hx
  refine hw x (sub ?_) b
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt ((norm_le_rad _).trans hx) (lt_min_iff.mp hr).1

end

lemma ma [Eye.ReverseAPI] (b) : Ev (Damping.Ma (1.0001 / θ.S) (face b v)) := by
  have i (b) : Ev (Damping.Freq (1.0001 / θ.S) (gi (face b v)) Damping.coreI) := by
    filter_upwards [(h.heard b).1] with _ heard
    obtain ⟨_, _, _, _, _, s, -⟩ := heard
    exact s.pole.freq_i s.arena (by upar at h.turf.tower) s.planned
  filter_upwards [i b, i (!b), (h.turn b).base, (h.turn (!b)).base, h.regular b]
    with _ i i' base base' cd
  have eq : face (!b) v = face true (face b v) := by cases b <;> simp
  rw [eq] at i' base'
  exact ⟨base, i, Eye.ReverseAPI.freqD (Bool.rec base base')
    (fun _ hx => (cd.of_le (by decide)).contDiffAt (isOpen_X.mem_nhds hx)) i'⟩

variable [SiteCore] [HeaderFace] [Sector.API] [Eye.ReverseAPI]

lemma side {ρ : ℝ} (hr : ρ ∈ Ioo 0 l.radius) (farm : Farm.Valid ⟨θ, ρ⟩)
    (ht : Ev (∀ b x, rad x ≤ ρ → Track v b x)) (b) :
    Ev (HostSide ⟨θ, ρ⟩ ⟨p, face b v, face b v⟩) := by
  have r := h.turn b
  obtain ⟨audible, tracks⟩ := h.heard b
  have sect (u) := h.loop.sectors b u hr.1 hr.2
  have arena : Ev (∃ P ξ, (sheet v b).Arena (gi (face b v)) P Sector.R ξ ∧
      (wire b).shift P = wire b) := by
    filter_upwards [audible, (r.swim_i h.two).periodic_corr] with _ a per
    obtain ⟨_, _, _, _, _, s, -⟩ := a
    exact ⟨_, _, s.arena, per⟩
  have si := Sector.transfer_I _ farm.velocity (HeaderFace.sector farm) arena fun τ => by
    obtain ⟨u, t⟩ := exists_tick (Cyl.shift q) τ
    exact ⟨_, _, (tracks τ u t).arenaWindow ((h.loop.stave b).arena u), (sect u).1, (sect u).2.2⟩
  have round := Sector.transfer_round farm.rho_lt r.base fun τ => by
    obtain ⟨u, t⟩ := exists_tick (Cyl.shift q) τ
    exact ⟨_, r.base_seed u, (sect u).2.1, (r.plus t).metric⟩
  filter_upwards [audible, si, round, h.ma b, ht] with _ a si round ma ht
  obtain ⟨_, _, _, _, _, s, -⟩ := a
  refine ⟨ma.base, ma.base, ma, ⟨_, _, _, _, _, _, s.arena.setting, s.arena.only, s.band,
    s.reg, s.pole, s.planned, si.1, si.1, round, round, si.2⟩, ?_⟩
  intro x hx
  cases b
  · exact ht false x hx
  · exact (track_face _ _ _).mpr (ht true x hx)

lemma home [Sheet.BasinAPI] [Sheet.RayAPI] [Sheet.LabelAPI] [LensAPI]
    [HeaderIntro] [HeaderWorld] [SiteBridge]
    (hc : coreLevel ≤ 101 * θ.M) (prism : Ev (PrismWard v)) :
    ∃ φ : Farm, φ.θ = θ ∧ RawHost φ k := by
  obtain ⟨ρ, hr, track⟩ := h.radius_choice
  let φ : Farm := ⟨θ, ρ⟩
  have farm : φ.Valid := ⟨h.turf, hr.1, hr.2.trans h.loop.tiny⟩
  refine ⟨φ, rfl, ev_const.mp ?_⟩
  have side := h.side hr farm track
  filter_upwards [h.pos, h.vacuum, prism, side false, side true] with _ pos raw prism side side'
  let s : Shell := ⟨p, v, v⟩
  have cd : IsCd φ.j v := raw.cd.of_le (by exact_mod_cast h.high)
  have header : Header φ 0.202 s := Header.of_front farm (by norm_num) le_rfl pos
    ⟨raw.echo, raw.echo, cd, cd, (s.dirty_empty rfl).trans_subset (empty_subset _),
      (s.rev.dirty_empty rfl).trans_subset (empty_subset _)⟩ prism side side'
  refine ⟨s, Dwells.of_reg header ?_, rfl, raw.cd⟩
  have reg : Render.Reg 2 p v :=
    ⟨isCut_two, pos, raw.echo, cd.of_le (by exact_mod_cast hc), header.damped.of_le hc,
      raw.vac, Or.inr one_lt_two, raw.intrinsic _ pos dvd_rfl⟩
  exact reg.at_full one_lt_two (cutAll_pos _)

end Concert

open scoped Render.ModuleShortcut

/-! ## Pacing the loop

Variant of `Sphere.Rowing.Drum`: pacing gas instead of vacuum; just a
single cycle, no anchoring needed. At multiples of log 2 use the pacing
shadow estimate; for other zooms use CSS.
-/

namespace Pace

open Render.GasPace Sphere.Rowing

private def steps (l : Loop) (q : ℕ) (i : ℤ) : Render.Seed :=
  l.seed (i / (q : ℝ))

variable {m j a S : ℕ} {l : Loop} (hl : l.Valid (gasBudget m) j a S) {q : Hy ℕ}
include hl

lemma sample {i : Hy ℤ} {u : ℝ} (hi : Tick (Cyl.shift q) (Cyl.shift i) u) :
    (GasPace.scale 2 m).Tendsto (fun _ : UIdx => steps l q i) uf (l.seed u) := by
  obtain ⟨k, n⟩ := hi
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [Cyl.shift, Int.cast_natCast, mul_div_mul_right _ _ h2] at n
  intro ε hε
  have hu := hl.cont u
  have hm := (seedC_drop (le_gasBudget m)).tendsto hu
  filter_upwards [n.ev (hm ε hε)] with _ e
  have : l.seed (i / (q:ℝ) - k) = steps l q i := by
    simpa [steps] using hl.per.sub_zsmul_eq (x := i / (q:ℝ)) k
  rwa [this] at e

lemma kit {n : ℕ} (high : coreLevel ≤ n) (room : n + loss 1 + 100 ≤ m) :
    GasPace.Kit 2 m n (range l.seed) := by
  refine ⟨isCut_two, high, room, ?_, ?_, ?_⟩
  · rw [← hl.per.image_Icc zero_lt_one 0]
    have drop := seedC_drop (c := gasMode 2) (le_gasBudget m)
    exact Gauge.compact_image isCompact_Icc (fun u _ => drop.mem (hl.gas u).mem)
      (fun u _ ε h => Eventually.filter_mono nhdsWithin_le_nhds (drop.tendsto (hl.cont u) ε h))
  · rintro _ ⟨u, rfl⟩; exact (hl.gas u).reg.plot
  · rintro _ ⟨u, rfl⟩; exact (hl.gas u).gentle

variable (hq : Near atTop (Cyl.shift q))
include hq

lemma slow {δ : ℝ} (hδ : 0 < δ) :
    Ev (GasPace.Slow 2 m (range l.seed) δ (steps l q)) := by
  have step : Ev (∀ i, GasPace.scale 2 m (steps l q (i+1) - steps l q i) δ) := by
    refine ev_forall.mpr fun i => ?_
    obtain ⟨u, hi⟩ := exists_tick (Cyl.shift q) (Cyl.shift i)
    have hj : Tick (Cyl.shift q) (Cyl.shift (i+1)) u := by
      apply hi.shift_small
      simp only [Cyl.shift_add, add_sub_cancel_left]
      exact tendsto_const_nhds.div_atTop hq.tendsto
    filter_upwards [sample hl hj _ (half_pos hδ), sample hl hi _ (half_pos hδ)] with _ hj hi
    simpa only [sub_sub_sub_cancel_right, add_halves] using seedC_solid.valid.sub hj hi
  exact step.mono fun t => ⟨fun _ => ⟨_, rfl⟩, t⟩

theorem beat [GasPaceAPI] {n : ℕ} (high : coreLevel ≤ n) (room : n + loss 1 + 100 ≤ m)
    (pos : Ev (0 < q)) :
    ∃ y : Hy Render.Seed,
      (Ev (Plot (gasMode 2) q y ∧ (seedC (gasMode 2) n).mem y ∧ Damping.Gentle n y.1)) ∧
      ∀ {a : Hy ℝ} {u}, Tick (Cyl.shift q) a u → Rowing.Local n (zoom a y.1) (l.g u) := by
  obtain ⟨P, ε, B, good⟩ := GasPaceAPI.make (kit hl high room)
  have hm : n ≤ m := by omega
  have hg := hm.trans (le_gasBudget _)
  have s := slow hl hq good.εpos
  let y : Hy Render.Seed := P (steps l q)
  refine ⟨y, ?_, ?_⟩
  · filter_upwards [s, pos] with _ slow pos
    refine ⟨good.period slow pos ?_, ⟨_, good.bound slow⟩, (good.gentle slow).of_le hg⟩
    intro i
    have hq : (q:ℝ) ≠ 0 := by positivity
    rw [steps, Int.cast_add, Int.cast_natCast, add_div, div_self hq, hl.per]; rfl
  intro a u tick
  obtain ⟨i, r, nr⟩ := near_shift_one a
  have ti : Tick (Cyl.shift q) (Cyl.shift i) u := by
    apply tick.shift_small
    simpa [Near, neg_sub] using nr.tendsto.neg.div_atTop hq.tendsto
  have cd (x) : IsCd n (l.g x) := by
    obtain ⟨_, h⟩ := ((hl.gas x).of_le hg).metric_mem
    exact h.isCd
  have atTick : Rowing.Local n (zoom (Cyl.shift i) y.1) (l.g u) := by
    have loc : Rowing.Local n (steps l q i).1 (l.g u) :=
      of_cdGauge_tendsto (cd u)
        (Gauge.tendsto_prod.mp ((seedC_drop hm).tendsto (sample hl ti))).1
    refine loc.shadow (.of_forall (cd _)) ?_ ?_
    · exact s.mono fun slow => zoom_cd (good.bound slow).1.isCd _
    · rintro z ⟨x, hx, nz⟩
      obtain ⟨R, _, hR⟩ := (nz.map_nhds (contDiffAt_ell (m := 0) hx).continuousAt).bounded
      rw [Near, Metric.tendsto_nhds]
      intro b hb
      obtain ⟨δ, hδ, shadow⟩ := good.shadow R _ (half_pos hb)
      filter_upwards [slow hl hq hδ.1, hR, nz.open isOpen_X hx] with _ slow hr hz
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (cnorm_nonneg ..), zoom_shift]
      exact (shadow slow i z ⟨hz, abs_le.mp hr.le⟩).trans_lt (half_lt_self hb)
  have w := atTick.move nr
  have : zoom r (l.g u) = l.g u := congrArg Prod.fst ((hl.gas u).css _ (Real.exp_pos r))
  rw [this] at w
  refine w.replace (.of_forall ?_)
  intro _
  funext x
  simp only [zoom, Bichar.dilate, ← mul_smul, ← Real.exp_add, add_sub_cancel]

end Pace

/-! ## Realization and conclusion -/

private lemma apply_high {i j : ℕ} {P : Hy (ℕ → Prop)} {N : Hy ℕ}
    (h : Ev (∀ᶠ n in atTop, P n)) (s : Std i P)
    (lt : i < j) (ge : Ev (giant j ≤ N)) : Ev (P N) := by
  have b : Ev (∃ k, ∀ n, k ≤ n → P n) := h.mono eventually_atTop.1
  obtain ⟨k, sk, hk⟩ := (Std.ev_exists (k := i) (by ustd [s])).mp b
  filter_upwards [hk, sk.lt_giant lt, ge] with _ hk low ge using hk N (low.le.trans ge)

public section
variable [LoopAPI] [RealizeAPI] [GasPaceAPI]
  [EAlg.GeometryAPI] [Kernel.API] [Kernel.LocalBrightAPI] [Coord.KillingAPI]
  [Sheet.TransferAPI] [Sheet.GentleTransferAPI] [Sheet.PoleAPI] [Sheet.BasinAPI]
  [Sheet.RayAPI] [Sheet.LabelAPI] [ChangeAPI] [LensAPI] [DiskPastAPI] [Sector.API] [Eye.ReverseAPI]
  [SiteCore] [HeaderFace] [HeaderIntro] [HeaderWorld] [SiteBridge]

private theorem perform (k G : ℕ) (hk : 60 ≤ k) (hG : 24 ≤ G) :
    ∀ᶠ a : ℕ in atTop, ∀ᶠ S : ℕ in atTop,
      ∀ θ : Turf, θ.G = G → θ.a = a → θ.S = S → θ.Valid →
        101*θ.M ≤ k → coreLevel ≤ 101*θ.M →
        ∃ φ : Farm, φ.θ = θ ∧ RawHost φ k := by
  -- Choose the cost for the kernel and statistical realization.
  obtain ⟨m, cycle⟩ := Vacuum.cycling
  obtain ⟨j, render⟩ := RealizeAPI.realize (k+6) m
  let n := max (k+6) j
  have hn : k+6 ≤ n := le_max_left ..
  have hj : j ≤ n := le_max_right ..
  filter_upwards [LoopAPI.loop (gasBudget (n + loss 1 + 100)) G hG] with a ha
  filter_upwards [ha] with S hS θ hG' ha' hS' turf high hc
  subst G; subst a; subst S
  obtain ⟨l, hl⟩ := hS

  -- For q → ∞, pace the gas and realize a vacuum station.
  let q : Hy ℕ := giant 1
  have qpos : Ev (0 < q) := (Std.const 0).lt_giant (by decide : 0 < 1)
  have np : Near atTop (Nat.cast (R := ℝ) q) := near_atTop.mpr fun x =>
    ((Std.const x).lt_giant_real (by decide : 0 < 1)).mono le_of_lt
  have nq : Near atTop (Cyl.shift q) := by
    simp only [Cyl.shift, Int.cast_natCast]
    exact np.tendsto.atTop_mul_const (Real.log_pos (by norm_num))
  obtain ⟨y, gas, window⟩ := Pace.beat hl nq (by omega : coreLevel ≤ n) le_rfl qpos

  have vacuum : Ev (∃ p v, 0 < p ∧ q ∣ p ∧ Vacuum.Goal (k+6) m p (q:ℝ) y.1 v) := by
    filter_upwards [gas, near_atTop.mp np 2] with _ g h
    exact render q y _ g.1 ((seedC_drop hj).mem g.2.1) (g.2.2.of_le hj) h
  obtain ⟨p, vacuum⟩ := ev_exists.mp vacuum
  obtain ⟨v, vacuum⟩ := ev_exists.mp vacuum
  have loops : Looping (Cyl.shift p) (Cyl.shift q) := by
    refine ⟨nq, ?_⟩
    filter_upwards [vacuum] with _ h
    obtain ⟨z, hz⟩ := h.2.1
    have hp := hz ▸ h.1
    exact ⟨z, Int.natCast_pos.mpr (Nat.pos_of_mul_pos_left hp),
      by rw [hz, mul_comm, Nat.cast_mul, Cyl.shift_mul]⟩

  -- Kernel argument: get geometric comparison and witnesses at all scales.
  have rawGas : Ev (Echo p y.1 ∧ IsCd ((k+6 : ℕ) : ℕ∞ω) y.1) := by
    filter_upwards [vacuum, gas] with _ h g
    obtain ⟨_, hm⟩ := (seedC_drop hn).mem g.2.1
    exact ⟨g.1.echo.of_dvd h.2.1, hm.1.isCd⟩
  obtain ⟨d, ride, -, bright⟩ := cycle (k := k) (w := l.g)
    (by omega : 60 ≤ k+6) le_rfl np loops (vacuum.mono fun h => h.2.2) rawGas
    (fun u => (hl.bare u).base false)
    (fun u => congrArg Prod.fst (hl.even u))
    (fun tick => (window tick).drop hn)

  have c : Concert k _ θ l p q v y.1 d :=
    ⟨turf, high, hl, vacuum.mono (fun h => h.1),
      vacuum.mono (fun h => h.2.2.base.of_le (by omega)), ride⟩
  refine c.home hc (PrismWard.create (c.vacuum.mono (fun h =>
    ⟨h.good, h.cd.of_le (by exact_mod_cast le_trans (by decide : 2 ≤ 60) hk)⟩)) ?_)
  intro a b x hx r hr sub
  obtain ⟨u, tick⟩ := exists_tick (Cyl.shift q) a
  exact bright tick hr sub (hl.lit u b _ (Or.inl (by rwa [sp_tx])))

theorem performAPI : RawHostAPI := by
  have hk : Ev (60 ≤ giant 500) := by upar
  have hg : Ev (24 ≤ Param.graphG) := by upar
  have start := (hk.and hg).mono fun h => perform _ _ h.1 h.2
  have sk : Std 500 (giant 500) := by upar
  have sg : Std 500 Param.graphG := by upar
  have sa : Std 1000 Param.invHalf := by upar
  have next := apply_high start (by ustd [sk, sg]) (by decide : 500 < 1000)
    (N := Param.invHalf) (by upar)
  have last := apply_high next
    (by ustd [sk.mono (by decide : 500 ≤ 1000), sg.mono (by decide : 500 ≤ 1000), sa])
    (by decide : 1000 < 2000) (N := Param.S) (by upar)
  have high : Ev (101 * Param.turf.M ≤ giant 500) := by upar
  have hc : Ev (coreLevel ≤ 101 * Param.turf.M) := by
    filter_upwards [(Std.const coreLevel).lt_giant (by decide : 0 < 20)] with _ hc
    change coreLevel ≤ 101 * giant 20
    omega
  constructor
  filter_upwards [last, Param.turf_valid, high, hc] with _ h valid high hc
  exact h _ rfl rfl rfl valid high hc

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.TwoTone.performAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone

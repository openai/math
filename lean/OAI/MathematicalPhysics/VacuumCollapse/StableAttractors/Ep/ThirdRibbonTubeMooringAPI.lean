module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeMooring

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Descends -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.KitSpacing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Dock -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSteeringAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWindEpoch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI

-- internal

/-!
# Nominal placement of rails

Exact ruling timestamps and nominal launch comparison at the installed station,
halo clearance, segregation and stripe pricing.

* `Dock.Travel`: the pointwise part; launch and clock matching. Both chart
  traces map back to the same master launch at common stamp.
* Here (`Dock` namespace): external comparisons.
  - Cold sample and key comparisons via zoom labels (`On.cold`);
    live stamps correspond to live casts in the inner chart in the sense
    of `On.live`, `On.live_at`.
  - Segregation via kit separation after switch to a common cylinder.
  - Stripe interpolating price between the thick and thin tail labels.
  - Halo clearance at the work end via a common shell estimate (`Peel`),
    culminating in `On.safe`.
  - Assemble pilots, journeys and catalog.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

noncomputable section

open scoped Accelerate

namespace Dock
open scoped Dominance Price Tactic.Generic VDom

open Set Filter Topology Ribbon Kit Wedge
open Cyl hiding radial
open Moor hiding stamp

variable [Epoch]

/-! ## Setup -/

/-- External context: one epoch with suitable background estimates. In particular,
`Back k` holds at almost every index. -/
structure LitDay (k : Constants) : Prop where
  back : Ev (Back k)
  rims : Rims
  rates_good : Source.Good cfg rates
  spacing : Spacing
  ladder : Ladder
  pose (t : ℋ ℝ) : ordinary.Safe Source.ChartWay.site (station.orbit.pose t)
  descent : Descent
  zoom (n : ℋ ℤ) : Zoom.FollowsZoom station.wideZoom (n * Δ) flatStation.wideZoom

/-- Same, with a chosen lens. -/
structure On (k : Constants) (i : ℋ Lens) : Prop extends LitDay k where
  ok : Ev i.Ok

lemma Back.lit [Cur] {k : Constants} {i : Lens} (h : Back k) (hi : i.Ok) :
    Lit k i := ⟨h, hi⟩

lemma LitDay.onLens {k : Constants} (H : LitDay k) {i : ℋ Lens} (hi : Ev i.Ok) :
    On k i := ⟨H, hi⟩

lemma On.lit {k : Constants} {i : ℋ Lens} (H : On k i) : Ev (Lit k i) :=
  (H.back.and H.ok).mono fun h => h.1.lit h.2

variable {k : Constants} {i j : ℋ Lens} {t : ℋ ℝ}

omit [Epoch] in
lemma supply : Usually (∃ k : Constants, LitDay k) := by
  generic[20] ep =>
    have : Steering := demand% steering
    have : StationBounds := demand% station_bounds
    have hs := demand% Kit.spacing
    have hr := demand% rims
    have hg := demand% rates_good
    obtain ⟨A, hA⟩ := hs.atlas
    obtain ⟨B, hB⟩ := hr.point
    obtain ⟨c, hc, hsp⟩ := sweep_speed
    refine ⟨⟨A, B, c⟩, ?_, hr, hg, hs, demand% ladder, StationBounds.pose_safe,
      demand% descent, demand% station_wideZoom⟩
    have hw := demand% station_winds
    have he := demand% station_rates
    have hp := demand% station_period
    have ho := demand% station_roomy
    evt [hA, hB, hsp, hw, he, hp, ho, nominalGeometry, Tariff.early (-4)]
      with hA hB hsp hw he hp ho hn hlo
    have gd : Cyl.Good ((3:ℕ):ℕ∞) station.G := by
      apply hw.opt.good.of_le
      have := hw.many
      exact_mod_cast (show 3 ≤ 4*cfg.M from by omega)
    refine
      { atlas := hA
        rim := hB
        cpos := hc
        winds := hw
        good := CoreModel.wide_good gd hw.opt.pos hw.opt.periodic
        rate := he
        charted := { hw.charted with }
        regular := CoreModel.wide_regular gd hw.opt.pos hw.opt.periodic (by decide)
        periodic := ?_
        δpos := ho.wide.buffer
        large := ho.wide.large
        geom := hn
        speed := hsp
        early := hlo }
    rw [← hp]
    exact CoreModel.wide_periodic gd hw.opt.pos hw.opt.periodic

namespace LitDay
variable (hd : LitDay k)
include hd

lemma Apos : 0 < k.A := Ev.const_iff.mp (hd.back.mono fun h => h.atlas.pos)

lemma Bpos : 0 < k.B := by
  have : 1 ≤ k.B := Ev.const_iff.mp (hd.back.mono fun h => h.rim.one_le)
  price

lemma cpos : 0 < k.c := Ev.const_iff.mp (hd.back.mono fun h => h.cpos)

lemma buffer : 0 < k.buffer := Ev.const_iff.mp (hd.back.mono fun h => h.buffer)

lemma Cpos : 0 < k.C := Ev.const_iff.mp (hd.back.mono fun h => h.Cpos)

lemma design_pos : 0 < design.B := by
  have : 2 ≤ design.B := Ev.const_iff.mp (hd.back.mono fun h => h.large)
  price

lemma weights : Weights rates := hd.rates_good.weights

lemma dil_fleck {b : ℋ ℝ} {q r : ℋ (X 3)} (hp : Ev (0 < b)) (hb : K.Bd 0 b)
    (hf : Fleck q r) : Fleck (dil rates b q) (dil rates b r) := by
  refine Fleck.pi fun n => Fleck.smul_left (hf.coord n) ?_
  change K.Bd 0 (b ^ wt rates n)
  dominance only [hp, hb, (hd.weights.wt_mem n).1]

end LitDay

omit [Epoch] in
lemma close_iff {E : Type} [NormedAddCommGroup E] (x y : ℋ E) :
    Close x y ↔ Fleck x y := by
  unfold Fleck Close
  simp only [dist_eq_norm]
  constructor <;> intro h <;> dominance only [h]

omit [Epoch] in
lemma fleck_lip {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x y : ℋ E} {a b : ℋ F} {C : ℝ} (h : Fleck x y)
    (he : Ev (dist a b ≤ C * dist x y)) : Fleck a b := by
  simp only [dist_eq_norm] at he
  exact Fleck.of_not_lo (by dominance only [h.not_lo, he])

omit [Epoch] in
lemma fleck_rad {x y : ℋ (X 4)} (h : Fleck x y) : Fleck (rad x) (rad y) :=
  fleck_lip (C := 2) h (Ev.all (rad_lip ..))

/-! ## Cold samples and live stamps -/

namespace On
variable (hi : On k i)
include hi

lemma cold_lt (hc : Frost (rail i) t) (a : ℝ) : Ev (t < a) :=
  hc.lt (Ev.all hi.rates_good.pos.le) (show ordinary.Dom rates.κ 1 from cv_const.dom)
    cv_const.dom

/-- At any cold (power-small depth) time the comoving sample agrees
up to a fleck with its label at the past end, by the zoom tail estimate. -/
lemma cold (h : Frost (rail i) t) :
    Fleck ((Cast.rule i).sample (t+i.t)) (station.wideZoom.label i.t i.t i.z) := by
  obtain ⟨j, o, z, T, hj⟩ := hi.descent.lens hi.ok
  have ha : Cv (Zoom.offset (mark j) (i.t, i.t, i.z)) (o.t, o.t, z) :=
    hj.time.prodMk_nhds (hj.time.prodMk_nhds hj.z)
  have hu : Follows (t+i.t-mark j) atBot := by
    simp only [add_sub_assoc]
    exact Filter.Tendsto.atBot_add (tendsto_atBot.2 fun b => (hi.cold_lt h b).mono fun he => he.le)
      hj.time
  have hk := hi.rates_good.pos
  obtain ⟨c, hc, hu⟩ := (hi.zoom j).tail_dist (a := (i.t, i.t, i.z)) (u := t+i.t)
    ha hu (hj.exits.start.trans (by price only)) hj.run.basin
  simp only [add_sub_cancel_right] at hu
  change ordinary.Dom ((Cast.rule i).sample (t+i.t) - station.wideZoom.label i.t i.t i.z)
    (Real.exp (c*t)) at hu
  have hf : ¬ K.Lo 0 (Real.exp (rates.κ * t)) := Fleck.zero_iff.mp h.depth
  have e : Ev (Real.exp (c*t) = Real.exp (rates.κ * t) ^ (c/rates.κ)) := by
    evt []
    rw [← Real.exp_mul]
    congr 1; field_simp
  exact Fleck.of_not_lo (by dominance only [hu, hf, e, div_pos hc hk])

lemma label_ord : ordinary.Dom (Cast.rule i).y 1 := by
  have : Ev (‖(Cast.rule i).y‖ ≤ k.A) := hi.lit.mono fun h => h.label_le
  dominance only [this]

lemma label_unit : ordinary.Dom (1 : ℋ ℝ) ‖(Cast.rule i).y‖ := by
  have : Ev (design.B⁻¹ ≤ ‖(Cast.rule i).y‖) := hi.lit.mono fun h => h.run.label
  dominance only [this, hi.design_pos]

lemma key_ord : ordinary.Dom (rail i).key 1 := by
  have : Ev (‖(rail i).key‖ ≤ k.A+k.A^2) := hi.lit.mono fun h => h.key_le
  dominance only [this]

lemma cold_low : Frost (rail i) (album i).s.lo := by
  have hd : K.Negl ((album i).s.d (album i).s.lo) :=
    Tariff.early_negl hi.rates_good.pos
  change ¬ K.g.Dom (1 : ℋ ℝ) ((album i).s.d (album i).s.lo)
  dominance only [hd]

/-- In particular at the launch (lower) time; this sample gives the key. -/
lemma key_label :
    Fleck (rail i).key.1 (station.wideZoom.label i.t i.t i.z).1 := by
  refine Fleck.trans (Fleck.of_eq ?_) (hi.cold hi.cold_low).fst
  evt []
  rw [← start_base, add_comm]
  rfl

lemma key_y : Fleck (X.tail (rail i).key.1) (Cast.rule i).y :=
  hi.key_label.tail

lemma key_unit : ordinary.Dom (1 : ℋ ℝ) ‖X.tail (rail i).key.1‖ := by
  dominance only [hi.label_unit, hi.key_y.not_lo]

lemma sample_cold (hc : Frost (rail i) t) :
    Fleck ((Cast.rule i).sample (t+i.t)).1 (rail i).key.1 :=
  (hi.cold hc).fst.trans hi.key_label.symm

/-- Cast criterion. -/
lemma here (ht : Ev (t ≤ i.finish)) : Cast.Here (.rule i) t where
  ok := hi.ok
  has := by
    evt [ht]
    refine ⟨ht, fun h => False.elim (h ⟨i, rfl⟩), ?_⟩
    rintro ⟨_, _, e⟩; cases e

end On

/-- Depth at nominal time `t + i.t` in the inner cylinder. -/
def d [Cur] (i : Lens) (t : ℝ) := (Cast.rule i).d (t+i.t)

lemma dpos (i : ℋ Lens) (t : ℋ ℝ) : Ev (0 < d i t) := Ev.all (depth_pos ..)

lemma dlo (i : ℋ Lens) (t : ℋ ℝ) : K.Lo 0 (d i t) ↔ ¬ Frost (rail i) t := by
  change K.Lo 0 (Real.exp (rates.κ * (t+i.t-i.t))) ↔
    ¬ ¬ K.g.Dom (1 : ℋ ℝ) (Real.exp (rates.κ * t))
  simp only [add_sub_cancel_right, not_not]
  constructor <;> intro h <;> dominance only [h]

namespace On
variable (hi : On k i)
include hi

lemma d_ord (ht : Ev (t+i.t ≤ i.finish)) : ordinary.Dom (d i t) 1 := by
  have hk := hi.rates_good.pos
  have hup : Ev (d i t ≤ Real.exp (rates.κ * design.B)) := by
    evt [ht, hi.lit] with ht h
    change Real.exp (rates.κ * ((t+i.t) - i.t)) ≤ _
    exact Real.exp_le_exp.mpr (by price only [ht, h.escape.2, hk])
  dominance only [hup, dpos i t]

/-- Cold times in the rail sense correspond to dead casts in the kit sense. -/
lemma live (ht : Ev (t+i.t ≤ i.finish)) :
    Cast.Live (.rule i) (t+i.t) ↔ ¬ Frost (rail i) t := by
  rw [← dlo]
  exact ⟨fun h => h.mag.2, fun h => ⟨hi.here ht, show K.Mag 0 (d i t) by vdom [h, hi.d_ord ht]⟩⟩

/-- Inner line read at warm stamp: the cast is live. Indeed a cold
centered cylinder time is early enough for the stamp not to differ. -/
lemma live_at {a : ℋ ℝ} (ha : Ev (a ∈ i.lineTimes .inner))
    (he : Ev (stamp i .inner a = t)) (hw : ¬ Frost (rail i) t) :
    Cast.Live (.rule i) a := by
  have hle : Ev (a-i.t+i.t ≤ i.finish) := by simp only [sub_add_cancel]; exact ha
  have hnf : ¬ Frost (rail i) (a-i.t) := by
    intro hf
    have ht : Ev (a-i.t = t) := by
      evt [hi.lit, hi.cold_lt hf 0, he] with h h0 he
      exact (h.early_time (by price only [h.hi_pos, h0])).2.symm.trans he
    exact hw (hf.mono (Ev.all hi.rates_good.pos.le)
      (by evt [ht]; exact ht.ge))
  simpa only [sub_add_cancel] using (hi.live hle).mpr hnf

lemma travel {s : Side} (ht : Ev (t ≤ (xAlbum i).hi))
    (hs : Ev (inCylinder s ((rail i).line t))) :
    ∃ a : ℋ ℝ, Ev (a ∈ i.lineTimes s) ∧ Ev (stamp i s a = t) ∧
      Ev (readCylinder s ((rail i).line t) = evtAt i s a) := by
  have hv : Ev (∃ a ∈ i.lineTimes s, stamp i s a = t) := by
    evt [hi.lit, ht, hs] with h ht hs
    exact h.cover ht hs
  obtain ⟨a, ha⟩ := Ev.exists_iff.mp hv
  obtain ⟨ht', he⟩ := Ev.and_iff.mp ha
  refine ⟨_, ht', he, ?_⟩
  evt [hi.lit, ht', he] with h ht' he
  rw [← he]
  exact h.read_track (h.times_sub ht')

end On

/-! ## Segregation -/

variable {u : ℋ ℝ}

namespace On
variable (hi : On k i)
include hi

/-- Read close events in a common cylinder. -/
lemma chart_near (hj : On k j)
    (ht : Ev (t ≤ (xAlbum i).hi)) (hu : Ev (u ≤ (xAlbum j).hi))
    (hf : Fleck ((rail i).line t) ((rail j).line u)) :
    ∃ s : Side, Ev (inCylinder s ((rail i).line t)) ∧
      Ev (inCylinder s ((rail j).line u)) ∧
      Fleck (readCylinder s ((rail i).line t)) (readCylinder s ((rail j).line u)) := by
  have he := (fleck_rad hf).not_lo
  by_cases h : Ev (rad ((rail i).line t) ≤ 0.75)
  · refine ⟨.inner, ?_, ?_, hf⟩ <;> simp only [inCylinder] <;> vdom [he, h]
  have ha : Ev (0.5 ≤ rad ((rail i).line t)) := by vdom [h]
  have hb : Ev (0.5 ≤ rad ((rail j).line u)) := by vdom [h, he]
  refine ⟨.outer, ha, hb, fleck_lip (C := 1000) hf ?_⟩
  evt [ha, hb, hi.lit, hj.lit, ht, hu] with ha hb hi hj ht hu
  exact cross_lip _ (by price only [ha, hi.compact ht]) (by price only [hb, hj.compact hu])

/-- Warm separation: if two rail events are close and one is warm,
switch to a common cylinder and apply spacing. -/
lemma fan (hj : On k j)
    (ht : Ev (t ≤ (xAlbum i).hi)) (hu : Ev (u ≤ (xAlbum j).hi))
    (hw : ¬ Frost (rail i) t)
    (hf : Fleck ((rail i).line t) ((rail j).line u)) :
    Ev (i = j) ∧ Fleck t u := by
  obtain ⟨s, hs, hs', hff⟩ := hi.chart_near hj ht hu hf
  obtain ⟨a, ha, ea, ra⟩ := hi.travel ht hs
  obtain ⟨b, hb, eb, rb⟩ := hj.travel hu hs'
  have hf' := (Fleck.of_eq ra).symm.trans (hff.trans (Fleck.of_eq rb))
  have hc := (close_iff _ _).mpr hf'
  have same : Ev (i = j) := by
    cases s with
    | inner =>
      exact hi.spacing.silence.inner (hi.live_at ha ea hw) (hj.here hb) hc
    | outer => exact hi.spacing.silence.outer (hi.ok.and ha) (hj.ok.and hb) hc
  have hdt : Fleck a b := hf'.coord 0
  refine ⟨same, fleck_lip (C := k.c⁻¹) hdt ?_⟩
  evt [hi.lit, ha, hb, same, ea, eb] with h ha hb same ea eb
  rw [← ea, ← eb, ← same]
  rw [← same] at hb
  exact (h.dist_stamp (h.times_sub ha) (h.times_sub hb)).2

lemma cold_here (hc : Frost (rail i) t) :
    Ev (t+i.t ≤ i.finish) := by
  evt [hi.lit, hi.cold_lt hc 0] with h ht
  price only [ht, h.finish_lt]

variable {L M : ℋ Loom} {x : ℋ (X 4)}

lemma mimic (hc : Frost (rail i) t)
    (hy : Fleck (uncom focus rates i.t (L.back x)) (X.cons (t+i.t) (rail i).key.1)) :
    Mimic (.rule i) (t+i.t) (L.back x) where
  toHere := hi.here (hi.cold_here hc)
  time := (close_iff _ _).mpr (hy.coord 0).symm
  sample := (close_iff _ _).mpr ((hi.sample_cold hc).trans hy.tail.symm)

lemma apart (hj : On k j)
    (hi' : Footprint (xRail i) L t x)
    (hj' : Footprint (xRail j) M u x)
    (he : Ev (L.pose = M.pose)) :
    Ev (i = j) := by
  have ht : Ev (t ≤ (xAlbum i).hi) := hi'.range.mono fun h => h.2
  have hu : Ev (u ≤ (xAlbum j).hi) := hj'.range.mono fun h => h.2
  have hf : Fleck ((rail i).line t) ((rail j).line u) := hi'.near.symm.trans hj'.near
  by_cases hc : Frost (rail i) t
  swap; exact (hi.fan hj ht hu hc hf).1
  by_cases hc' : Frost (rail j) u
  swap
  · evt [(hj.fan hi hu ht hc' hf.symm).1] with e
    exact e.symm
  -- Both cold. At either stamp we have a mimic on the same aligned event;
  -- apply deep separation.
  have fj : Mimic (.rule j) (u+j.t) (L.back x) := by
    apply hj.mimic hc'
    refine Fleck.trans (Fleck.of_eq ?_) (hj'.ice hc')
    evt [he]
    unfold Loom.back
    rw [he]
    rfl
  have fi : Mimic (.rule i) (t+i.t) (L.back x) := hi.mimic hc (hi'.ice hc)
  have hd := hi.spacing.deep.dead fi fj (fun h => (hi.live (hi.cold_here hc)).mp h hc)
    (Ev.all (not_printing j))
  exact hd.mono fun e => Cast.rule.inj e.symm

lemma atX (ht : Rail.At (rail i) t) : Rail.At (xRail i) t :=
  (hi.lit.and ht).mono fun h => ⟨h.2.1, h.2.2.trans h.1.longer_le⟩

lemma extend_foot (hx : Footprint (rail i) L t x) : Footprint (xRail i) L t x where
  range := hi.atX hx.range
  near := hx.near
  ice := hx.ice

end On

lemma LitDay.xSegregated (hd : LitDay k) : Segregated xRail where
  apart hi hj := (hd.onLens hi).apart (hd.onLens hj)
  fan hi hj := by
    intro _ _ _ _ _ _ hx hy hw h
    exact (hd.onLens hi).fan (hd.onLens hj)
      (hx.range.mono fun h => h.2) (hy.range.mono fun h => h.2)
      hw (hx.near.symm.trans (h.trans hy.near))

lemma LitDay.segregated (hd : LitDay k) : Segregated rail where
  apart hi hj := by
    intro _ _ _ _ _ hx hy
    exact hd.xSegregated.apart hi hj
      ((hd.onLens hi).extend_foot hx) ((hd.onLens hj).extend_foot hy)
  fan hi hj := by
    intro _ _ _ _ _ _ hx hy
    exact hd.xSegregated.fan hi hj
      ((hd.onLens hi).extend_foot hx) ((hd.onLens hj).extend_foot hy)

/-! ## Stripe

At (time, angle) = (`t`, `x`), split lenses by price (0.80 or 0.98).
For each price `p`, take the distance to their tail labels, capped at
one. Distances are taken in the frames of the respective lenses:
the angle as seen at lens `i` is `adil rates (depth rates t i.t) x`.
`rate` interpolates the prices by the ratio of the difference and sum
of the two distances; `stripe` gives width by `waist`. -/

namespace Stripe

section
variable [Cur] (t : ℝ) (x : X 2) (p : ℝ)

/-- Candidates for defining distance. -/
def candidates : Set ℝ :=
  insert 1 {r | ∃ i : Lens, i.Ok ∧ lensPrice i.track = p ∧ proximity i t x = r}

lemma lower : 0 ∈ lowerBounds (candidates t x p) := by
  rintro _ (rfl | ⟨_, _, _, rfl⟩)
  · price
  · exact dist_nonneg

lemma nonempty : (candidates t x p).Nonempty := ⟨1, Or.inl rfl⟩

lemma below {r : ℝ} (hr : r ∈ candidates t x p) :
    distance t x p ≤ r := csInf_le ⟨_, lower ..⟩ hr

lemma dist_bounds : distance t x p ∈ Icc 0 1 :=
  ⟨le_csInf (nonempty ..) (lower ..), below _ _ _ (Or.inl rfl)⟩

lemma dist_le (i : Lens) (hi : i.Ok) (hp : lensPrice i.track = p) :
    distance t x p ≤ proximity i t x :=
  below _ _ _ (.inr ⟨i, hi, hp, rfl⟩)

lemma rate_bounds : rate t x ∈ Icc 0.80 0.98 := by unfold rate; price

lemma in_bounds (t : ℝ) (θ : X 2) :
    stripe t θ ∈ Icc (waist 0.98) (waist 0.80) := by
  rw [stripe_eq]
  price +logs only [H.one_lt, rate_bounds t θ]

omit [Cur] in
lemma adil_shift (t c u : ℝ) (y : X 2) :
    adil rates (depth rates t u) (adil rates (depth rates c t) y) =
    adil rates (depth rates c u) y := by
  rw [adil_adil (depth_pos ..).le (depth_pos ..).le, mul_comm, depth_mul]

/-- The interpolant is invariant under time change with matched dilation. -/
lemma invariant (t c : ℝ) (y : X 2) :
    rate t (adil rates (depth rates c t) y) = rate c y := by
  simp only [rate, distance, proximity, adil_shift]

end

lemma Ev_dist (t : ℋ ℝ) (x : ℋ (X 2)) (p : ℋ ℝ) :
    Ev (distance t x p ∈ Icc 0 1) := Ev.all (dist_bounds ..)

/-- Up to a fleck we can assume the minimum is achieved. -/
lemma approx (t : ℋ ℝ) (x : ℋ (X 2)) (p : ℋ ℝ) :
    Fleck (distance t x p) 1 ∨
    ∃ i : ℋ Lens, Ev i.Ok ∧ Ev (lensPrice i.track = p) ∧
      Fleck (distance t x p) (proximity i t x) := by
  have ht : Ev (∃ r ∈ candidates t x p, r < distance t x p + K.val⁻¹) :=
    Ev.all (exists_lt_of_csInf_lt (nonempty ..) (lt_add_of_pos_right _ (inv_pos.mpr K.pos)))
  obtain ⟨r, hr⟩ := Ev.exists_iff.mp ht
  obtain ⟨hm, hlt⟩ := Ev.and_iff.mp hr
  have le : Ev (distance t x p ≤ r) := hm.mono fun a => below _ _ _ a
  have hf : Fleck (distance t x p) r := Fleck.of_not_lo (by vdom [le, hlt])
  change Ev (r = 1 ∨ ∃ i : Lens, i.Ok ∧ lensPrice i.track = p ∧ proximity i t x = r) at hm
  simp only [Ev.or_iff, Ev.exists_iff, Ev.and_iff] at hm
  rcases hm with e | ⟨i, hi, ep, e⟩
  · exact .inl (hf.trans (Fleck.of_eq e))
  · exact .inr ⟨_, hi, ep, hf.trans (Fleck.of_eq e).symm⟩

variable {x : ℋ (X 2)}

lemma tiny {p : ℋ ℝ} (h : Fleck (distance t x p) 0) :
    ∃ i : ℋ Lens, Ev i.Ok ∧ Ev (lensPrice i.track = p) ∧
      Fleck (adil rates (depth rates t i.t) x) (Cast.rule i).y := by
  rcases approx t x p with ha | ⟨i, hi, ep, ha⟩
  · have : K.Lo 0 (1 : ℋ ℝ) := by dominance only
    exact (Fleck.zero_iff.mp (ha.symm.trans h) this).elim
  · exact ⟨_, hi, ep, (close_iff _ _).mp (Fleck.zero_iff.mp (ha.symm.trans h))⟩

variable (hd : LitDay k)
include hd

lemma scale {b : ℋ ℝ} {y : ℋ (X 2)} (hp : Ev (0 < b)) (hb : K.Bd 0 b)
    (hf : Fleck x y) : Fleck (adil rates b x) (adil rates b y) := by
  simpa only [tail_dil, X.tail_cons] using
    (hd.dil_fleck hp hb ((Fleck.refl (0 : ℋ ℝ)).cons hf)).tail

/-- An angle matches at most one lens (up to a fleck in that lens's frame),
by separation applied in the earlier frame. -/
lemma unique (hi : Ev i.Ok) (hj : Ev j.Ok)
    (hi' : Fleck (adil rates (depth rates t i.t) x) (Cast.rule i).y)
    (hj' : Fleck (adil rates (depth rates t j.t) x) (Cast.rule j).y) :
    Ev (i = j) := by
  wlog hle : Ev (i.t ≤ j.t) generalizing i j
  · have h := this hj hi hj' hi' ((Ev.not_iff.mpr hle).mono (fun hh => le_of_not_ge hh))
    exact h.mono fun e => e.symm
  have hp : Ev (0 < depth rates j.t i.t) := Ev.all (depth_pos ..)
  have he : Ev (depth rates j.t i.t ≤ 1) := by
    have hk := hd.rates_good.pos
    evt [hle]
    unfold depth
    rw [Real.exp_le_one_iff]
    price only [hk, hle]
  have hf : Fleck (Cast.rule i).y (adil rates (depth rates j.t i.t) (Cast.rule j).y) :=
    hi'.symm.trans ((Fleck.of_eq (Ev.all (adil_shift ..).symm)).trans
      (scale hd hp (by dominance only [hp, he]) hj'))
  by_contra h
  have hne := Ev.not_iff.mpr h
  exact (close_iff _ _).mpr hf (hd.spacing.deep.y (c := Cast.rule j) hi hj
    (hne.mono fun h => ⟨not_printing _, fun e => h (Cast.rule.inj e.symm)⟩))

/-- Hence the denominator isn't power-small. -/
lemma denom (t : ℋ ℝ) (x : ℋ (X 2)) :
    K.Lo 0 (distance t x 0.80 + distance t x 0.98) := by
  by_contra h
  have ha : Ev (0 ≤ distance t x 0.80) := Ev.all (dist_bounds ..).1
  have hb : Ev (0 ≤ distance t x 0.98) := Ev.all (dist_bounds ..).1
  have h₁ : Fleck (distance t x 0.80) 0 :=
    Fleck.zero_iff.mpr (by dominance only [ha, hb, h])
  have h₂ : Fleck (distance t x 0.98) 0 :=
    Fleck.zero_iff.mpr (by dominance only [ha, hb, h])
  obtain ⟨i, hi, ei, fi⟩ := tiny h₁
  obtain ⟨j, hj, ej, fj⟩ := tiny h₂
  apply Ev.const_iff.mp
  evt [unique hd hi hj fi fj, ei, ej] with h ei ej
  rw [h, ej] at ei
  price only [ei]

/-- Accordingly at a match the interpolant clamps to the exact price. -/
lemma price_exact (hi : Ev i.Ok) (hf : Fleck (adil rates (depth rates t i.t) x) (Cast.rule i).y) :
    Ev (rate t x = lensPrice i.track) := by
  have ht : Ev (distance t x (lensPrice i.track) ≤ proximity i t x) := by
    evt [hi]; exact dist_le _ _ _ _ hi rfl
  have hq : ¬ K.Lo 0 (proximity i t x) := (close_iff _ _).mpr hf
  have force : Ev (4 * distance t x (lensPrice i.track) <
      distance t x 0.80 + distance t x 0.98) := by
    vdom [ht, hq, denom hd t x, Ev_dist t x (lensPrice i.track), Ev_dist t x 0.80, Ev_dist t x 0.98]
  evt [force]
  dsimp only [rate]
  unfold lensPrice at force ⊢
  split_ifs at force ⊢ <;>
    price only [force, (dist_bounds t x 0.80).1, (dist_bounds t x 0.98).1]

/-- Stability under flecks at angles not power-small. Any near-minimizer
`i` at `x` sees it bounded (proximity and label bounded), so the dilation factor
from `t` to `i.t` is subpower by `rho`; `y` looks the same up to a fleck. -/
lemma distance_close {y : ℋ (X 2)} (hb : K.g.Dom (1 : ℋ ℝ) ‖x‖)
    (hf : Fleck x y) (p : ℋ ℝ) :
    Fleck (distance t x p) (distance t y p) := by
  wlog le : Ev (distance t x p ≤ distance t y p) generalizing x y
  · exact (this (by dominance only [hb, hf.not_lo]) hf.symm
      ((Ev.not_iff.mpr le).mono fun h => le_of_not_ge h)).symm
  rcases approx t x p with a | ⟨i, hi, ep, a⟩
  · exact Fleck.of_not_lo (by vdom [a.not_lo, le, Ev_dist t y p])
  have hp : Ev (0 < depth rates t i.t) := Ev.all (depth_pos ..)
  have m : K.g.Dom (proximity i t x) 1 := by vdom [a.not_lo, Ev_dist t x p]
  have w := hd.weights
  have hu : K.g.Dom (rho rates (adil rates (depth rates t i.t) x)) 1 := by
    unfold proximity at m
    exact w.rho_dom_one.mpr (by vdom [m, (hd.onLens hi).label_ord])
  have d : K.Bd 0 (depth rates t i.t) := by
    simp only [w.rho_adil (depth_pos ..).le] at hu
    dominance only [hu, w.one_dom_rho.mpr hb]
  have hc : Fleck (proximity i t x) (proximity i t y) := by
    simp only [proximity, dist_eq_norm]
    exact ((scale hd hp d hf).sub (Fleck.refl _)).norm
  have up : Ev (distance t y p ≤ proximity i t y) := by
    evt [hi, ep]; exact dist_le _ _ _ _ hi ep
  exact Fleck.of_not_lo (by vdom [le, up, (a.trans hc).not_lo])

omit hd [Epoch] in
lemma fleck_div {a b c d : ℋ ℝ} (ha : K.Bd 0 a) (hb : K.Lo 0 b)
    (hc : Fleck a c) (hd' : Fleck b d) :
    Fleck (a/b) (c/d) := by
  have hu : K.Lo 0 d := by dominance only [hb, hd'.not_lo]
  have e : Ev (a/b-c/d = ((a-c) - a/b * (b-d))/d) := by
    have nb : Ev (b ≠ 0) := by dominance only [hb]
    have nd : Ev (d ≠ 0) := by dominance only [hu]
    evt [nb, nd]
    field_simp
    ring
  exact Fleck.of_not_lo (by dominance only [e, hc.not_lo, hd'.not_lo, ha, hb, hu])

lemma rate_close {y : ℋ (X 2)} (hb : K.g.Dom (1 : ℋ ℝ) ‖x‖) (hf : Fleck x y) :
    Fleck (rate t x) (rate t y) := by
  have h (p : ℝ) := distance_close (t := t) hd hb hf p
  have hd' : K.Bd 0 (distance t x 0.80 - distance t x 0.98) := by
    vdom [Ev_dist t x 0.80, Ev_dist t x 0.98]
  have hr := fleck_div hd' (denom hd t x) ((h _).sub (h _)) ((h _).add (h _))
  dsimp only [rate]
  apply hr.of_le
  evt []
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact clip _ _
where
  clip (a b : ℝ) : |max 0.80 (min 0.98 (0.89+a)) - max 0.80 (min 0.98 (0.89+b))| ≤ |a-b| := by
    price only

omit hd in
lemma waist_dom {p q : ℋ ℝ} (h : Fleck p q) :
    K.g.Dom (waist p) (waist q) := by
  have le : H.g.Dom (waist p) (waist q) := by
    intro c hc
    evt [h.ev hc] with hd
    price +logs only [H.one_lt, hd]
  dominance only [le]

lemma striped (R : ℋ ℝ) (h : Ev (1 ≤ R ∧ R ≤ RSolver)) :
    Spool.Ok ⟨R, stripe⟩ where
  rate := by
    change K.g.Dom R RSolver
    vdom [h]
  one_le := h.mono fun hr => hr.1
  pos := by
    evt []
    change ∀ t θ, 0 < stripe t θ
    intro t θ; rw [stripe_eq]
    price only [H.pos]
  small t θ := by
    let := hd.ladder
    have he : Ev (‖R * stripe t θ‖ ≤ 1) := by
      evt [h]
      rw [Real.norm_eq_abs, stripe_eq]
      unfold RSolver σSolver at h
      price +logs only [H.one_lt, rate_bounds t θ, h]
    change K.g.Dom (R * stripe t θ) 1
    dominance only [he]
  comparable t u c y z _ hb h := by
    change K.g.Dom (stripe t (adil rates (depth rates c t) y))
      (stripe u (adil rates (depth rates c u) z))
    simp only [stripe_eq, invariant]
    exact waist_dom (rate_close hd hb h)

end Stripe

namespace Back
open Stripe
variable [Cur] (h : Back k)
include h

lemma echo_sub (t : ℝ) (x : X 2) (p : ℝ) (j : ℤ) :
    candidates t x p ⊆ candidates (t+mark j) x p := by
  rintro _ (rfl | ⟨i, hi, hp, rfl⟩)
  · exact .inl rfl
  · refine .inr ⟨i.shift j, hi, hp, ?_⟩
    unfold proximity
    rw [(h.lit hi).echo_t, (h.lit hi).echo_y, depth_add]

lemma period : Function.Periodic stripe Δ := by
  intro t
  funext x
  have e (p) : distance (t+Δ) x p = distance t x p := by
    have e₁ := h.echo_sub t x p 1
    have e₂ := h.echo_sub (t+Δ) x p (-1)
    simp only [mark, Int.cast_neg, Int.cast_one, neg_mul, one_mul, add_neg_cancel_right] at e₁ e₂
    exact congrArg sInf (e₂.antisymm e₁)
  rw [stripe_eq, stripe_eq]
  simp only [Moor.rate, e]

end Back

/-!
## Halo clearance

Allow a warm event to vary by a fleck in master coordinates,
a cold one by a fleck in comoving coordinates. In aligned coordinates,
both obey the same shell estimates at the scale of nominal depth,
hence enjoy good clearance relative to barriers and work rims.
-/

section

abbrev D [Cur] := drum 100

/-- At stamp `t` through work stop (hence well before seam). -/
structure Seen (k : Constants) (i : ℋ Lens) (t : ℋ ℝ) : Prop extends On k i where
  time : Ev (t ≤ (album i).hi)

/-- Nominal sample position. -/
def p [Cur] (i : Lens) (t : ℝ) := ((Cast.rule i).sample (t+i.t)).1
/-- Nominal aligned event. -/
def align [Cur] (i : Lens) (t : ℝ) := station.orbit.psi ((rail i).line t)

/-- Shared shell property of aligned event `z`: after peeling off
depth `b`, comparable to nominal depth, `z` reveals a spatial position `q`
matching the nominal sample `p` up to a fleck. -/
structure Peel (k : Constants) (i : ℋ Lens) (t : ℋ ℝ)
    (z : ℋ (X 4)) (b : ℋ ℝ) (q : ℋ (X 3)) : Prop extends Seen k i t where
  bpos : Ev (0 < b)
  upper : ordinary.Dom b (d i t)
  lower : ordinary.Dom (d i t) b
  sample : Fleck q (p i t)
  shell : Ev (D.rel z = dil rates b q)

variable {x y z : ℋ (X 4)}
  {b : ℋ ℝ} {q : ℋ (X 3)}

lemma On.seen (hi : On k i) (ht : Ev (t ∈ Icc (album i).s.lo (album i).hi)) : Seen k i t :=
  ⟨hi, ht.mono fun h => h.2⟩

lemma rel_com [Cur] (c : ℝ) (y : X 4) :
    D.rel (com focus rates c y) = dil rates (depth rates c (y 0)) (X.tail y) := by
  rw [Drum.rel, tail_com]
  exact add_sub_cancel_left _ _

namespace Seen
variable (ht : Seen k i t)
include ht

lemma end_le : Ev (t + i.t ≤ i.finish) :=
  (ht.lit.and ht.time).mono fun h => (h.1.as_cast h.2).1

lemma samples :
    Ev (design.B⁻¹ ≤ ‖p i t‖ ∧ ‖p i t‖ ≤ design.B ∧
      (d i t ≤ design.B⁻¹ → design.B⁻¹ ≤ ‖X.tail (p i t)‖)) := by
  evt [ht.lit, ht.end_le] with h he
  obtain ⟨a, b, c, _⟩ := h.run.bounds _ he
  refine ⟨a, b, fun hd => c ?_⟩
  change depth station.v i.t _ ≤ _
  rw [h.rate]
  exact hd

lemma pord : ordinary.Dom (p i t) 1 := by
  vdom [ht.samples]

lemma punit : ordinary.Dom (1 : ℋ ℝ) ‖p i t‖ := by
  vdom [ht.samples, ht.design_pos]

lemma angular (hd : Cv (d i t) 0) : ordinary.Dom (1 : ℋ ℝ) ‖X.tail (p i t)‖ := by
  have h : Ev (design.B⁻¹ ≤ ‖X.tail (p i t)‖) :=
    (ht.samples.and (hd.eventually (ge_mem_nhds (inv_pos.mpr ht.design_pos)))).mono
      fun a => a.1.2.2 a.2
  vdom [h, inv_pos.mpr ht.design_pos]

lemma posn : Ev (align i t = com focus rates i.t (X.cons (t+i.t) (p i t))) := by
  evt [ht.lit, ht.time] with h he
  have h0 := h.charted.event_read i.t (t+i.t) ((Cast.rule i).pose (t+i.t))
  change X.cons (t+i.t) (p i t) = uncom focus station.v i.t
    (station.orbit.psi ((Cast.rule i).pt (t+i.t))) at h0
  rw [h.rate] at h0
  rw [h0, com_uncom, ← (h.as_cast he).2.1]
  rfl

lemma time_eq : Ev (align i t 0 = t+i.t) := by
  evt [ht.posn] with h
  simp [h]

lemma nominal : Peel k i t (align i t) (d i t) (p i t) where
  toSeen := ht
  bpos := dpos i t
  upper := .refl
  lower := .refl
  sample := Fleck.refl _
  shell := by
    evt [ht.posn] with h
    rw [h, rel_com, X.tail_cons, X.cons_zero]
    rfl

end Seen

/-! ### Shell estimates -/

namespace Peel
variable (hp : Peel k i t z b q)
include hp

lemma qord : ordinary.Dom q 1 := hp.sample.bounded hp.pord

lemma qunit : ordinary.Dom (1 : ℋ ℝ) ‖q‖ := by
  vdom [hp.sample.not_lo, hp.punit]

/-- Spatial distance to axis dominates depth, since no weight exceeds one. -/
lemma rel_bound : ordinary.Dom (d i t) ‖D.rel z‖ := by
  have hb := hp.upper.trans (hp.d_ord hp.end_le)
  have h : ordinary.Dom (b • q) ‖D.rel z‖ := by
    refine Gauge.Dom.pi fun n => ?_
    have e : Ev (D.rel z n = b ^ wt rates n * q n) := by
      evt [hp.shell] with s
      rw [s, dil_apply]
    change ordinary.Dom (b * q n) _
    have g : ordinary.Dom (D.rel z n) ‖D.rel z‖ := by vdom []
    dominance only [g, e, hb, hp.bpos, (hp.weights.wt_mem n).2]
  vdom [h, hp.qunit, hp.lower]

lemma punct : Ev (z ∈ D.punct) := by
  have h : Ev (0 < ‖D.rel z‖) := by dominance only [hp.rel_bound, dpos i t]
  exact h.mono fun a => sub_ne_zero.mp (norm_pos_iff.mp a)

lemma warm (hw : ¬ Frost (rail i) t) : K.Lo 0 (D.rel z) := by
  dominance only [hp.rel_bound, (dlo i t).mpr hw]

lemma near_zero (hr : Cv (D.rel z) 0) : Cv (d i t) 0 := by
  rw [cv_zero_iff] at hr ⊢
  dominance only [hr, hp.rel_bound]

lemma deep (hc : Frost (rail i) t) : ¬ K.Lo 0 (D.rel z) := by
  have hd : ¬ K.Lo 0 (d i t) := fun h => (dlo i t).mp h hc
  have hb : ¬ K.Lo 0 b := by vdom [hd, hp.upper]
  refine Fleck.zero_iff.mp ((Fleck.of_eq hp.shell).trans ?_)
  refine Fleck.pi fun n => Fleck.zero_iff.mpr ?_
  have h : K.Bd 0 (q n) := by vdom [hp.qord]
  change ¬ K.Lo 0 (b ^ wt rates n * q n)
  dominance only [hp.bpos, hb, h, (hp.weights.wt_mem n).1]

lemma deep_cv (hc : Frost (rail i) t) : Cv (D.rel z) 0 := by
  rw [cv_zero_iff]
  vdom [hp.deep hc]

lemma v_bound : ordinary.Dom (D.v z) b := by
  have he : Ev (D.v z = b * q 0) := by
    evt [hp.shell] with h
    simp [Drum.v, h]
  vdom [he, hp.qord]

lemma angle_eq : Ev (D.θ z = adil rates b (X.tail q)) := by
  evt [hp.shell] with h
  simp [Drum.θ, h]

lemma rho_eq : Ev (D.ρ z = b * rho rates (X.tail q)) := by
  have hw := hp.weights
  evt [hp.angle_eq, hp.bpos] with h hb
  change rho rates (D.θ z) = _
  rw [h, hw.rho_adil hb.le]

lemma rho_bound : ordinary.Dom (D.ρ z) b := by
  have hm : ordinary.Dom (rho rates (X.tail q)) 1 :=
    hp.weights.rho_dom_one.mpr (by
      have h : Ev (‖X.tail q‖ ≤ ‖q‖) := Ev.all (X.norm_tail_le _)
      vdom [hp.qord, h])
  dominance only [hp.rho_eq, hm]

/-- Near axis, depth small so `q` has tail of unit size. Hence `ρ`
dominates depth too, giving cuff control `|v| = O(ρ)`. -/
lemma rho_unit (hr : Cv (D.rel z) 0) : ordinary.Dom b (D.ρ z) := by
  have hm : ordinary.Dom (1 : ℋ ℝ) (rho rates (X.tail q)) :=
    hp.weights.one_dom_rho.mpr (by
      dominance only [hp.angular (hp.near_zero hr), hp.sample.tail.not_lo])
  dominance only [hp.rho_eq, hm]

lemma cuff (hr : Cv (D.rel z) 0) : ordinary.Dom (D.v z) (D.ρ z) :=
  hp.v_bound.trans (hp.rho_unit hr)

/-- Thus clearance between the barriers (as `rimWidth` tends to infinity). -/
lemma barriers (hr : Cv (D.rel z) 0) :
    Ev (D.v z ∈ Ioo (D.lo (D.θ z)) (D.hi (D.θ z))) := by
  obtain ⟨c, hc⟩ := hp.cuff hr
  have hrho : Ev (0 ≤ D.ρ z) := Ev.all (hp.weights.rho_nonneg _)
  have small := cv_zero_iff.mp (hp.near_zero hr)
  have le : Ev (D.ρ z ≤ 1) := by vdom [small, hp.rho_bound, hp.upper]
  have lt : Ev (0 < D.ρ z) := by vdom [hrho, hp.rho_unit hr, hp.bpos]
  have w := hp.weights
  evt [le, lt, hc, hp.rims.widthLarge (100 * (|c|+1))] with le lt hv hw
  have lo : D.lo (D.θ z) ≤ (-0.05*rimWidth) * D.ρ z := w.barrier_le_mul _ le_rfl
  have hi : (0.01*100*rimWidth - 1) * D.ρ z ≤ D.hi (D.θ z) := w.mul_le_barrier le le_rfl
  refine ⟨lo.trans_lt ?_, lt_of_lt_of_le ?_ hi⟩ <;> price only [lt, hv, hw]

end Peel

/-! ### Pose wobble and work margins -/

namespace Back
variable [Cur] (h : Back k)
include h

lemma sound : D.Sound := (h.rim.drum (levN 100)).sturdy.toSound

lemma fits : FitsRim k.B station.orbit.pose := h.rim.fits h.rim.station_near

lemma phi_psi (x : X 4) : station.orbit.phi (station.orbit.psi x) = x :=
  Source.chart_unchart (h.fits.valid _)

lemma psi_phi (x : X 4) : station.orbit.psi (station.orbit.phi x) = x :=
  Source.unchart_chart (h.fits.valid _)

lemma full_iff (x : X 4) {a : ℝ} (ha : a ∈ levels) :
    x ∈ (drum a).full ↔ station.orbit.phi x ∈ work a := by
  rw [← (h.rim.drum ha).full]
  exact ((Function.LeftInverse.injective h.psi_phi).mem_set_image).symm

end Back

namespace LitDay
variable (hd : LitDay k)
include hd

lemma phi_fleck (h : Fleck x y) : Fleck (station.orbit.phi x) (station.orbit.phi y) :=
  fleck_lip h (hd.back.mono fun a => a.fits.lip ..)

lemma psi_fleck (h : Fleck x y) : Fleck (station.orbit.psi x) (station.orbit.psi y) :=
  fleck_lip h (hd.back.mono fun a => a.fits.inv_lip ..)

/-- Fleck stability in pose: apply chart stability with both poses frozen. -/
lemma wobble (σ : Source.ChartWay) {L : ℋ Loom} (h : Nimble L (x 0)) :
    Fleck (σ.map L.pose x) (σ.map station.orbit.pose x) := by
  let a : ℋ (Source.Pose cfg) := L.pose (x 0)
  let b : ℋ (Source.Pose cfg) := station.orbit.pose (x 0)
  change Fleck a b at h
  have sb : ordinary.Safe Source.ChartWay.site b := hd.pose _
  have sa : ordinary.Safe Source.ChartWay.site a :=
    sb.perturb Source.Pose.isOpen_valid (by vdom [h.not_lo])
  have r : ordinary.Dom (a - b) ‖a - b‖ := by dominance only
  have d : ordinary.Dom (σ.map L.pose x - σ.map station.orbit.pose x) ‖a - b‖ :=
    (σ.unit_diff (k := 0) (x := x) (.const sa.dom) sa (.const sb.dom) sb (.const r)).val
  exact Fleck.of_not_lo (by dominance only [d, h.not_lo])

lemma phi_near (hz : Fleck z (align i t)) :
    Fleck (station.orbit.phi z) ((rail i).line t) :=
  (hd.phi_fleck hz).trans (Fleck.of_eq (hd.back.mono fun a => a.phi_psi _))

end LitDay

namespace Seen
variable (ht : Seen k i t)
include ht

lemma room (h : Fleck x ((rail i).line t)) : Ev (x ∈ work 99) := by
  have hr : Ev (dist x ((rail i).line t) ≤ (99-98)*rimDelta/k.B) := by
    vdom [h.not_lo, ht.rims.deltaPos, ht.rims.deltaMag, ht.Bpos]
  evt [ht.lit, ht.time, hr] with a he hx
  exact interior_subset
    ((a.rim.work _ (levN 98)).margin _ (levN 99) (by norm_num) _ (a.as_cast he).2.2 hx)

lemma terminal_rad : Ev (radial ((rail i).line (album i).hi) = 98*rimDelta) := by
  evt [ht.lit] with a
  rw [(a.as_cast le_rfl).2.1, hi_eq, sub_add_cancel]
  exact a.innerStop.radial_eq

lemma endpoint (h : Fleck x ((rail i).line t)) (hend : Fleck t (album i).hi) :
    Ev (x ∉ work 97) := by
  have hf : Fleck x ((rail i).line (album i).hi) :=
    h.trans (fleck_lip hend ((ht.lit.and ht.time).mono fun a =>
      a.1.track_lip (a.2.trans a.1.longer_le) a.1.longer_le))
  have hrad : Fleck (radial x) (98*rimDelta) :=
    (fleck_lip hf (ht.back.mono fun a => a.rim.lip ..)).trans (Fleck.of_eq ht.terminal_rad)
  have over : Ev (97*rimDelta < radial x) := by
    vdom [hrad.not_lo, ht.rims.deltaPos, ht.rims.deltaMag]
  exact over.mono fun ho hx => ho.not_ge hx.2

lemma inner (hz : Fleck (station.orbit.phi z) ((rail i).line t)) :
    Ev (z ∈ interior D.full) := by
  evt [ht.back, ht.room hz] with a hz
  exact (a.rim.drum_pair (levN 99) (levN 100) (by norm_num)).full
    ((a.full_iff _ (levN 99)).mpr hz)

end Seen

namespace Peel
variable (hp : Peel k i t z b q)
include hp

lemma patch : Ev (‖D.rel z‖ < D.patch →
    D.v z ∈ Ioo (D.lo (D.θ z)) (D.hi (D.θ z))) := by
  refine Ev.imp_iff.mpr fun (small : Ev (‖D.rel z‖ < rimPatch)) => hp.barriers ?_
  rw [cv_zero_iff]
  dominance only [small, cv_zero_iff.mp hp.rims.patchCv]

lemma casing (hx : Fleck x ((rail i).line t))
    (hz : Fleck (station.orbit.phi z) ((rail i).line t)) :
    FitsCase (rail i) t x z where
  near := hx
  master := hp.room hx
  warm := hp.warm
  cuff := hp.cuff
  endpt he := by
    evt [hp.back, hp.endpoint hx he, hp.endpoint hz he] with a hx hz
    exact ⟨hx, fun h => hz ((a.full_iff z (levN 97)).mp h)⟩
  aligned := by
    change Ev (z ∈ interior (D.wedge ∩ D.punct))
    evt [hp.back, hp.inner hz, hp.punct, hp.patch] with a hf hn hb
    rw [interior_inter, D.isOpen_punct.interior_eq]
    exact ⟨a.sound.mem_interior_wedge hf (fun h => (hb h).2), hn⟩
  not_under := by
    evt [hp.back, hp.patch] with a hb
    rintro ⟨hz, h⟩
    change z ∈ D.cove D.tail at hz
    obtain ⟨hr, _⟩ := a.sound.room z (a.sound.cove_mono (by price only [a.sound.tail_pos]) hz)
    exact (hb (by price only [hr, a.sound.patch_pos])).1.not_ge h

end Peel

/-! ### Warm halo -/

variable {L : ℋ Loom}

lemma fleck_rel (h : Fleck x y) : Fleck (D.rel x) (D.rel y) :=
  h.tail.sub (Fleck.refl focus)

namespace Seen
variable (ht : Seen k i t)
include ht

/-- Warm case: depth inversion costs subpower, preserving any aligned fleck. -/
lemma warm_peel (hw : ¬ Frost (rail i) t) (hz : Fleck z (align i t)) :
    Peel k i t z (d i t) (dil rates (d i t)⁻¹ (D.rel z)) where
  toSeen := ht
  bpos := dpos i t
  upper := .refl
  lower := .refl
  sample := by
    have hp : Ev (0 < (d i t)⁻¹) := (dpos i t).mono fun a => inv_pos.mpr a
    have hb : K.Bd 0 ((d i t)⁻¹) := by dominance only [(dlo i t).mpr hw]
    refine (ht.dil_fleck hp hb (fleck_rel hz)).trans (Fleck.of_eq ?_)
    evt [dpos i t, ht.nominal.shell] with hd h
    rw [h, dil_inv_dil hd]
  shell := (dpos i t).mono fun a => (dil_dil_inv a).symm

lemma warm (hw : ¬ Frost (rail i) t) (hx : Fleck x ((rail i).line t))
    (h : Nimble L (x 0)) : FitsCase (rail i) t x (L.back x) :=
  have hz : Fleck (L.back x) (align i t) := (ht.wobble .back h).trans (ht.psi_fleck hx)
  (ht.warm_peel hw hz).casing hx (ht.phi_near hz)

end Seen

/-! ### Cold halo -/

lemma depth_close (c : ℋ ℝ) (hf : Fleck t u) :
    ordinary.Dom (depth rates c t) (depth rates c u) := by
  have cv : ordinary.Dom (depth rates u t) 1 :=
    Cv.dom ((tendsto_const_nhds (x := rates.κ)).mul hf.cv).rexp
  have he : Ev (depth rates c u * depth rates u t = depth rates c t) :=
    Ev.all (depth_mul ..)
  dominance only [cv, he]

/-- Cold case: already given a comoving fleck, hence a shell,
allowing the depth to be read at actual (not nominal) time. -/
lemma Seen.cold_peel (ht : Seen k i t) (hc : Frost (rail i) t)
    (hy : Fleck y (X.cons (t+i.t) (rail i).key.1)) :
    Peel k i t (com focus rates i.t y) (depth rates i.t (y 0)) (X.tail y) where
  toSeen := ht
  bpos := Ev.all (depth_pos ..)
  upper := depth_close i.t (hy.coord 0)
  lower := depth_close i.t (hy.coord 0).symm
  sample := by
    have h := hy.tail
    simp only [X.tail_cons] at h
    exact h.trans (ht.sample_cold hc).symm
  shell := Ev.all (rel_com ..)

lemma LitDay.zone (hd : LitDay k) (h : Fleck z (X.cons t focus)) :
    Ev (z ∈ Spool.plain.slow.zone) := by
  have a := h.tail
  simp only [X.tail_cons] at a
  have small : Ev (‖D.rel z‖ ≤ min 0.25 rimTail) := by
    change Ev (‖X.tail z - focus‖ ≤ _)
    vdom [a.not_lo, hd.rims.tailPos, hd.rims.tailMag]
  evt [hd.back, small] with b small
  exact b.sound.mem_cove (le_min_iff.mp small).1 (le_min_iff.mp small).2

namespace Peel
variable (hp : Peel k i t z b q)
include hp

lemma axis (hc : Frost (rail i) t) (hu : Fleck (z 0) u) : Fleck z (X.cons u focus) := by
  have h : Fleck (X.tail z) focus := Fleck.of_not_lo (hp.deep hc)
  simpa only [X.cons_tail] using hu.cons h

/-- Cold aligned fleck: given time match, actual and nominal events
both match the same axis event up to a fleck. -/
lemma near (hc : Frost (rail i) t) (hz : Fleck (z 0) (t+i.t)) : Fleck z (align i t) :=
  (hp.axis hc hz).trans (hp.nominal.axis hc (Fleck.of_eq hp.time_eq)).symm

lemma zone_segment (hc : Frost (rail i) t) :
    Ev (segment ℝ (X.cons (z 0) focus) z ⊆ Spool.plain.slow.zone) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hw =>
    hp.zone ((hp.axis hc (Fleck.refl _)).symm.seg hw)

lemma active (hc : Frost (rail i) t) : Ev (z ∈ Spool.plain.slow.active) := by
  refine (hp.zone (hp.axis hc (Fleck.refl _))).and ?_
  exact (hp.barriers (hp.deep_cv hc)).mono fun h => ⟨h.1.le, h.2.le⟩

lemma stripe_cold (hc : Frost (rail i) t) (he : Ev (b = depth rates i.t (z 0))) :
    Ev (stripe (z 0) (D.θ z) = (rail i).c.s.ℓ) := by
  have h : Fleck (X.tail q) (Cast.rule i).y :=
    (hp.sample.trans (hp.sample_cold hc)).tail.trans hp.key_y
  have h₁ : Ev (adil rates (depth rates (z 0) i.t) (D.θ z) = X.tail q) := by
    evt [hp.angle_eq, he] with a g
    rw [a, g, Stripe.adil_shift, depth_self, adil_one]
  evt [Stripe.price_exact hp.toLitDay hp.ok ((Fleck.of_eq h₁).trans h)] with hr
  rw [stripe_eq, hr]
  rfl

end Peel

/-- Halo clearance. Warm: fleck in master ⇒ aligned fleck ⇒ shell.
Cold: comoving fleck ⇒ shell ⇒ aligned fleck ⇒ master fleck. -/
lemma On.safe (hi : On k i) : HaloSafe (rail i) where
  warm {_} ht hw {_} hx {_} h := (hi.seen ht).warm hw hx h
  cold {_} ht hc {y} hy {_} h :=
    let hp := (hi.seen ht).cold_peel hc hy
    have hz := hi.phi_near (hp.near hc (hy.coord 0))
    have hx := (hi.wobble .fwd (x := com focus rates i.t y) h).trans hz
    ⟨hp.casing hx hz, {
      deep := hp.deep hc
      shell := hp.rho_unit (hp.deep_cv hc)
      shell' := hp.rho_bound
      active := hp.active hc
      zone := hp.zone_segment hc
      stripe := hp.stripe_cold hc (Ev.all rfl)
    }⟩

end

/-! ## Album local finiteness -/

omit [Epoch] in
lemma finite_cover {ι : Type} (p : ι → Prop) (z : ι → ℝ)
    (hl : ∀ r : ℝ, {i | p i ∧ z i ∈ Icc (r-1) (r+1)}.Finite)
    (r : ℝ) : {i | p i ∧ |z i| ≤ r}.Finite := by
  obtain ⟨s, hs⟩ := (isCompact_Icc (a := -r) (b := r)).elim_finite_subcover
    (fun t => Ioo (t-1) (t+1)) (fun _ => isOpen_Ioo)
    (fun x _ => mem_iUnion.mpr ⟨x, by price⟩)
  apply (s.finite_toSet.biUnion (fun i _ => hl i)).subset
  rintro i ⟨hi, hz⟩
  obtain ⟨a, ha, hz⟩ := mem_iUnion₂.mp (hs (abs_le.mp hz))
  exact mem_iUnion₂.mpr ⟨a, ha, hi, Ioo_subset_Icc_self hz⟩

lemma LitDay.legit (hd : LitDay k) : Ev (album.Legit ∧ xAlbum.Legit) := by
  have hl : Ev (∀ r : ℝ, {i : Lens | i.Ok ∧ i.t ∈ Icc (r-1) (r+1)}.Finite) := by
    apply Ev.forall_iff.mpr
    intro r
    have hg : K.Bd 0 (r+1-(r-1)) := by vdom []
    obtain ⟨s, -, hs⟩ := hd.spacing.census.lens _ _ hg
    evt [hs]
    exact s.finite_toSet.subset (fun _ h => hs _ h.1 h.2)
  evt [hl]
  have hp : 0 < shutter := by price only [H.pos]
  have hw : 0 < R0^(-0.1:ℝ) := by price only [H.pos]
  constructor <;> exact ⟨fun _ _ => hp, fun _ _ => hw, finite_cover Lens.Ok Lens.t hl⟩

/-! ## Pilot commitments -/

namespace On
variable (hi : On k i)
include hi

lemma xhi_ord : ordinary.Dom (xAlbum i).hi 1 := by
  have h : Ev (0 < (xAlbum i).hi) := hi.lit.mono fun h => h.hi_pos.trans_le h.longer_le
  have h' : Ev ((xAlbum i).hi ≤ design.B + k.c⁻¹*(2*design.B)) :=
    hi.lit.mono fun h => h.xhi_le
  dominance only [h, h']

lemma reach (ht : Rail.Reach (xRail i) t) :
    Ev ((rail i).nominal.Runs t (rail i).key ∧
      rad ((rail i).nominal.E t (rail i).key) ≤ 1.4) := by
  obtain ⟨u, hu, hf⟩ := ht
  unfold Rail.At at hu
  evt [hi.lit, hu, hf.ev (mul_pos hi.cpos hi.buffer)] with h hu he
  have : u ≤ (xAlbum i).hi := hu.2
  rw [Real.norm_eq_abs] at he
  exact h.extend (by price only [he, this])

lemma deep_tail (ht : Ev (t ≤ (rail i).mast + 2)) :
    let A : ℋ Rail := rail i
    Ev (A.nominal.Deep t A.key ∧ (A.zed t).2 0 < 0) ∧
      ordinary.Dom (A.zed t) 1 ∧ ordinary.Dom (1 : ℋ ℝ) ((A.zed t).2 0) := by
  have hd : Ev ((rail i).nominal.Deep t (rail i).key ∧
      ‖(rail i).zed t‖ ≤ k.A + k.A^2 ∧
      ((rail i).zed t).2 0 ≤ -(k.A⁻¹^2)) := by
    evt [hi.lit, ht] with h ht
    rw [mast_eq] at ht
    obtain ⟨hm, he⟩ := h.deep_tail (t := t) (by price only [ht])
    refine ⟨hm, ?_⟩
    rw [he]
    exact h.scaled_sample _ (by price only [ht])
  dsimp only
  refine ⟨(hd.mono fun h => h.1).and ?_, ?_, ?_⟩
  all_goals vdom [hd, hi.Apos]

/-- Pilot on the extended rail. -/
lemma outer : Rail.Pilot (xRail i) where
  lo := by
    change K.g.Dom (-(Real.log K.val)^2) 1
    dominance only [Tariff.early_bd]
  hi := hi.xhi_ord
  mast := by
    change ordinary.Dom (rail i).mast 1
    simp only [mast_eq]
    dominance only
  order := by
    evt [hi.lit] with h
    change (album i).s.lo ≤ (rail i).mast ∧ (rail i).mast ≤ _ ∧ 0 ≤ (xAlbum i).hi
    rw [mast_eq]
    exact ⟨h.early, by price only, (h.hi_pos.trans_le h.longer_le).le⟩
  rates := Ev.all ⟨rfl, rfl⟩
  width := by
    let := hi.ladder
    evt [Tariff.lens i.track] with hl
    change 0 < waist (lensPrice i.track) ∧ RX ≤ (waist (lensPrice i.track))⁻¹
    price +logs only [hl, H.one_lt]
  line t _ := Ev.all (line_eq i t).symm
  runs _ ht := (hi.reach ht).mono fun h => h.1
  radius _ ht := ⟨1.4, by price only, (hi.reach ht).mono fun h => h.2⟩
  inner _ _ ht := (hi.lit.and ht).mono fun h => h.1.inner_radius' h.2
  deep _ _ ht := hi.deep_tail ht

lemma reachX (ht : Rail.Reach (rail i) t) : Rail.Reach (xRail i) t := by
  obtain ⟨_, hu, hf⟩ := ht
  exact ⟨_, hi.atX hu, hf⟩

lemma inner : Rail.Pilot (rail i) where
  lo := hi.outer.lo
  hi := by
    have h : Ev (0 < (album i).hi) := hi.lit.mono fun h => h.hi_pos
    have h' : Ev ((album i).hi ≤ (xAlbum i).hi) := hi.lit.mono fun h => h.longer_le
    change ordinary.Dom (album i).hi 1
    dominance only [h, h', hi.xhi_ord]
  mast := hi.outer.mast
  order := (hi.outer.order.and hi.lit).mono fun h => ⟨h.1.1, h.1.2.1, h.2.hi_pos.le⟩
  rates := hi.outer.rates
  width := hi.outer.width
  line _ ht := hi.outer.line _ (hi.atX ht)
  runs _ ht := hi.outer.runs _ (hi.reachX ht)
  radius _ ht := hi.outer.radius _ (hi.reachX ht)
  inner _ ht := hi.outer.inner _ (hi.reachX ht)
  deep _ _ ht := hi.deep_tail ht

/-- Specialize halo clearance to the base loom. -/
lemma pins (ht : Rail.At (rail i) t) : Rail.Pins (rail i) t where
  warm hw y hy := by
    have hf := hi.safe.warm ht hw hy (L := baseLoom) (Fleck.refl _)
    refine ⟨?_, hf.aligned.mono (fun h => (interior_subset h).1), ?_⟩
    · evt [hi.lit, hf.master] with h hy'
      have hle : rad y ≤ 0.3 := (h.rim.work 99 (levN 99)).small hy'
      exact hle.trans (by price only)
    · dominance! only [hf.warm hw]
  cold hc x hx := by
    obtain ⟨hf, hice⟩ := hi.safe.cold ht hc hx (L := baseLoom) (Fleck.refl _)
    exact ⟨hice.active.and (hf.aligned.mono fun h => (interior_subset h).2),
      by dominance! only [hice.shell]⟩

/-- Exact station journeys; here we import pointwise launch comparisons
from `Travel`. -/
lemma journey : Journey i where
  pilot := ⟨hi.inner, fun _ => hi.pins⟩
  outer := ⟨hi.outer, fun _ ht =>
    let hx := hi.pins ((ht.and hi.lit).mono fun h =>
      ⟨h.1.1, h.1.2.trans h.2.hi_pos.le⟩)
    ⟨hx.warm, hx.cold⟩⟩
  positive := hi.lit.mono fun h => h.factor_pos
  scale := by
    have hf : Ev (factor i ∈ Icc k.A⁻¹ k.A) := hi.lit.mono fun h => h.factor_bounds
    constructor <;> vdom [hi.Apos, hf]
  key := Ev.all (start_base _)
  returns p hp := by
    have hs : Ev (‖p - base i‖ < 0.01) :=
      hp.eventually ((continuous_norm.continuousAt).eventually
        (gt_mem_nhds (by simp only [norm_zero]; price only)))
    exact (hi.lit.and hs).mono fun h => h.1.returns_small _ h.2
  reads _ _ ht := ⟨k.c⁻¹, (hi.lit.and ht).mono fun h => h.1.reads (h.1.times_sub h.2)⟩
  tail t ht := by
    evt [hi.lit, ht] with h ht
    filter_upwards [h.rooted] with p r
    have s := h.from_deep_gate r (ht.trans r.to_gate)
    exact ⟨s.deep, s.zed⟩

lemma labelled : Labelled i where
  halo := hi.safe
  line _ ht :=
    ⟨hi.here (hi.seen ht).end_le, (hi.lit.and ht).mono fun h => (h.1.as_cast h.2.2).2.1⟩
  terminal := hi.lit.mono fun h => ⟨hi_eq _, h.hi_pos⟩
  buffer := by
    have hm : Ev (k.A⁻¹ ≤ (album i).hi) := hi.lit.mono fun h => h.hi_bound
    dominance only [hi.Apos, hm]
  longer := ⟨k.C⁻¹, inv_pos.mpr hi.Cpos, hi.lit.mono fun h => h.longer⟩
  mast := ⟨-4, by evt []; rw [mast_eq]; price only⟩
  bounded := hi.xhi_ord
  magnitude _ ht := (hi.live (hi.seen ht).end_le).mpr
  key := ⟨hi.key_ord, hi.lit.mono fun h => h.key_coord⟩
  label := ⟨hi.key_unit, hi.key_y⟩
  sample _ _ hc := hi.sample_cold hc

end On

lemma LitDay.finish (hd : LitDay k) : Moored where
  per h := (hd.onLens h).labelled
  striped := Stripe.striped hd _
  bounds := Ev.all Stripe.in_bounds
  period := hd.back.mono fun h => h.period
  legit := hd.legit.mono fun h => h.1
  xLegit := hd.legit.mono fun h => h.2
  segregated := hd.segregated
  xSegregated := hd.xSegregated
  echo := hd.back.mono fun h _ hi => (h.lit hi).echo_catalog
  schedule := ⟨_, hd.Cpos, hd.back.mono fun h _ hi => (h.lit hi).schedule⟩
  journey h := (hd.onLens h).journey

end Dock
end

-- end internal

/-- Nominal mooring package: rails, clearance, schedule, journeys. -/
public theorem moored : Usually Moored := /-impl-/
  Dock.supply.mono fun ⟨_, hd⟩ => hd.finish

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

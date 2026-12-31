module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsUncut
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.NominalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity.Seed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Convex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedgeDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.RimAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

/-! # Reference station and working domains for EFill

Here and throughout `Third.Fill.Cavity/*`: implementation modules for
`Nominal`, `SlotLink`, and `Lift`.

Through the cavity we arrange to keep convergence, with enough derivatives,
to the same reference as the station (namely `flatStation`). Below we prepare
the geometry, low-order limits and settings. We include barriers.

Orientation within the module and terminology in the implementation:

* At a `Level` we have two regular domains (`District`s) D, W.
  Unqualified `V` uses unweighted K estimates.
* `active` denotes the local settings including the negligible constraint
  feedback; `bg` as in `Seed` is the version with that part dropped (so in
  particular the auxiliary field `.a` is unchanged). Off the patch these
  are the same; on approach to a limit point `bg` reaches exactly the
  reference `refS`.
* We use `Phase`s (matching to a reference point after recentring
  modulo Δ) to handle arbitrary time translates. Also useful for uniform
  convergence and `Firm` (compact metric range).
* The finer estimate `Aligned` for the metric values guarantees enough
  clearance to use the natural barrier through D. For W we use
  `Guarded`, gotten by narrowing on W.
* At a regular template, we need `Mild` bounds: enough control
  relative to cavity width through high orders (at the intermediate
  scale ζ) and agreement to the limit profile at low orders, for
  stability of ray propagation. The assumptions on either domain
  before applying HFMax are packaged as a `Scene`.
* At the end we include some reasoning with fixed-order differentiability
  (`Soft`) and identities on these domains, and some checks on clearance of
  the uncut zone.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity

set_option autoImplicit false
open scoped Accelerate

open scoped Dominance Price

open Cyl ER Set Filter Topology

variable [Epoch] in
/-- Settings including the (negligible) constraint feedback. -/
abbrev active : ℋ Frozen :=
  (station.law .inner).freeze (gUNiceOn tuned)

/-- Inputs for this part of the filling argument. Used with a
`Ladder` hypothesis in scope (for `price`), as one uniform package. -/
class Env [Epoch] [Ladder] : Prop where
  ready : cfg.EReady
  wedges : Wedges
  patch : PatchBase
  raw : Raw
  fir : StationFIR
  setPoint : SetPoint active
  flat : flatStation.Good
  period : flatStation.L = Δ
  gd : Ev station.Good
  cvg : Station.Cvg station flatStation
  weights : Source.Good cfg rates
  k_station : Ev (station.v.κ = κ)
  patch_station : Ev (EqOn (station.g .inner) (flatStation.g .inner) readPatch)

/-! ## The two domains -/

abbrev Zone := Set (X 4)
abbrev V (D : ℋ Zone) := View.of K D
abbrev CavityZone [Epoch] [Cur] (r : ℝ) := work r \ wedge r

def Level (r : ℋ ℝ) : Prop := Ev (r ∈ levels)

theorem lv60 : Level 60 := .all (by norm_num [levels])

theorem lv68 : Level 68 := .all (by norm_num [levels])

theorem lv76 : Level 76 := .all (by norm_num [levels])

theorem lv80 : Level 80 := .all (by norm_num [levels])

variable {r r' : ℋ ℝ}

theorem level_of {b : ℝ} (hr : Ev (r ∈ Icc 0.1 b)) (hb : b ≤ 100) : Level r :=
  hr.mono fun h => ⟨h.1, h.2.trans hb⟩

variable [Epoch]

/-- Closed working domain suitable in particular for extension. -/
structure District (D : ℋ Zone) : Prop where
  closed : Ev (IsClosed D)
  cones : ∃ c : ℝ, 1 ≤ c ∧ Ev (Aug.HCones D c⁻¹)
  sub : Ev (D ⊆ tube 1)
  echo : Ev (Periodic (fun x => x ∈ D) Δ)

namespace District
variable {D : ℋ Zone} (h : District D)
include h

theorem domain : Ev (HFMax.Domain D) := by
  obtain ⟨c, hc, hc'⟩ := h.cones
  evt [h.closed, h.sub, hc'] with a b d
  exact ⟨a, b, _, inv_pos.mpr (zero_lt_one.trans_le hc), d⟩

theorem safe {S : Scale} : S.Safe (Harbor.bestPast D) := by
  obtain ⟨c, hc, hc'⟩ := h.cones
  exact Scale.safe_bestPast_of_geom c (.and (.all hc) (.and h.closed hc'))

theorem reg {S : Scale} {x : ℝ} : (View.of S D).Reg x := h.safe.reg

end District

theorem tubeD : Ev (work r ⊆ tube 1) := .all (fun hx => hx.1)

variable [Ladder] [Env]

/-- Uniform constant from the wedge geometry. -/
def geomConst : ℝ := Env.wedges.geom.choose

theorem geom : Ev (WedgesAt geomConst) := Env.wedges.geom.choose_spec

theorem geom_one : 1 ≤ geomConst := Ev.const_iff.mp (geom.mono fun h => h.one_le)

theorem geom_pos : 0 < geomConst := zero_lt_one.trans_le geom_one

namespace Level

variable (hr : Level r)
include hr

theorem props : Ev (WorkProps geomConst r) :=
  (geom.and hr).mono fun h => h.1.work r h.2

theorem level : Ev (WedgeLevel geomConst r) :=
  (geom.and hr).mono fun h => h.1.level r h.2

theorem sub : Ev (wedge r ⊆ work r) := Env.wedges.ev_subset_work hr

theorem D : District (work r) where
  closed := hr.props.mono fun h => h.closed
  cones := ⟨_, geom_one, hr.props.mono fun h => h.cones⟩
  sub := tubeD
  echo := hr.props.mono fun h => h.echo

theorem W : District (wedge r) where
  closed := hr.level.mono fun h => h.closed
  cones := ⟨_, geom_one, hr.level.mono fun h => h.cones⟩
  sub := (hr.sub.and tubeD).mono fun h => h.1.trans h.2
  echo := hr.level.mono fun h => h.echo

theorem mono (hr' : Level r') (h : Ev (r ≤ r')) : Ev (wedge r ⊆ wedge r') :=
  Env.wedges.ev_mono hr hr' h

theorem patch : Ev (readPatch ⊆ wedge r) :=
  (Env.patch.wedge.and hr).mono fun h => h.1 r h.2

end Level

/-! ## Settings and convergence to the reference -/

abbrev refG : TenF := flatStation.g .inner
abbrev refS : Frozen := flatStation.frozen .inner
abbrev statG : ℋ TenF := station.g .inner
abbrev statS : ℋ Frozen := station.frozen .inner

theorem patch_tube : readPatch ⊆ tube 1 := Ev.const_iff.mp <|
  (lv60.patch.and lv60.W.sub).mono fun h => h.1.trans h.2

theorem period_pos : 0 < Δ := Env.period ▸ Env.flat.bg.pos

theorem same_law : Ev (station.law .inner = flatStation.law .inner) := by
  evt [Env.cvg.par, Env.cvg.period] with hp hl
  unfold Background.law
  rw [hp, hl]

theorem stat_a : Ev (statS.a = refS.a) := by
  evt [Env.fir.ia.exact, Env.patch_station, same_law] with hi he hl
  change (station.law .inner).base.a + (station.law .inner).ia statG =
    (flatStation.law .inner).base.a + (flatStation.law .inner).ia refG
  rw [← hl]
  congr 1
  funext x
  exact (hi.germ_congr (fun y hy => he hy.1)).eq_of_nhds

theorem ref_lam : refS.lam = 0 := by
  apply Ev.const_iff.mp
  evt [Env.fir.lam, same_law] with h he
  change ((flatStation.law .inner).pre refG).lam = 0
  rw [← he]
  funext x
  simp [Law.pre, h]

theorem ref_f : refS.f = 0 := by
  apply Ev.const_iff.mp
  let := Env.ready
  evt [Env.fir.ic.exact, Env.fir.cap, Env.fir.f, same_law] with hi hc hf he
  rw [he] at hi hc hf
  have h : (flatStation.law .inner).ic ((flatStation.law .inner).C refG) =
      (flatStation.law .inner).ic 0 := by
    funext x
    exact (hi.germ_congr (fun y hy => Env.flat.bg.inner_C y (patch_tube hy.1))).eq_of_nhds
  have hz : (flatStation.law .inner).ic 0 = 0 := by simpa using hi.smul 0 0
  simp only [refG, refS, Background.frozen, Law.freeze, Law.pre, hf, hc, Pi.zero_apply, add_zero,
    zero_sub, neg_eq_zero] at h ⊢
  rw [h, hz]

theorem bg_smooth : Ev (COn ⊤ bg.a (tube 1)) := Env.setPoint.a_reg

theorem bg_per : Ev (Periodic bg.a Δ) := Env.setPoint.periodic.mono fun h => h.1

theorem bg_sym {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym ⊤ bg.a x 1 1 := Env.setPoint.a x hx

theorem bg_close (x : ℋ (X 4)) :
    K.g.Sym ⊤ (bg.a - refS.a) x 1 (H.val ^ (-0.55 : ℝ)) := by
  have h := Env.setPoint.close x
  apply h.congr
  evt [stat_a] with he
  rw [← he]
  exact .rfl

theorem ref_a_reg : COn 101 refS.a (tube 1) := by
  intro y hy
  apply Ev.const_iff.mp
  evt [(bg_close y).uc 101 le_top, (bg_sym (.all hy)).uc 101 le_top]
    with h hg
  simpa only [Pi.sub_apply, sub_sub_cancel] using! hg.sub h

variable {x : ℋ (X 4)} {y : X 4}

theorem bg_cv (hxy : Cv x y) (hy : y ∈ tube 1) :
    CvJet 101 bg.a x refS.a y :=
  .perturb_scale (.fixed (ref_a_reg y hy) hxy)
    ((bg_close x).lower le_top) (by dominance! only)

theorem stat_per : Ev (Periodic statG Δ) := by
  evt [Env.gd, Env.cvg.period] with h hp
  rw [← Env.period, ← hp]
  exact h.bg.periodic .inner

/-- Matching limit jets of metric and settings. -/
structure Phase (x : ℋ (X 4)) (y : X 4) : Prop where
  mem : y ∈ tube 1
  metric : CvJet (Station.nearLevel cfg) statG x refG y
  settings : CvJet 101 bg.a x refS.a y

private theorem phase_of (hx : Ev (x ∈ tube 1)) (m : ℋ ℤ)
    (hc : Cv (x + X.cons (m * Δ) 0) y) : Phase x y := by
  have he : Ev (x + X.cons (m * Δ) 0 ∈ tube 1) :=
    hx.mono fun h => ((PeriodCompact.tube period_pos 1).periodic.int_mul m x).mpr h
  have hy := (tube_closed 1).mem_of_tendsto hc he
  exact ⟨hy, .of_slip stat_per (Env.cvg.inner _ _ hc he), .of_slip bg_per (bg_cv hc hy)⟩

theorem phase (hx : Ev (x ∈ tube 1)) : ∃ y, Phase x y := by
  obtain ⟨m, _, y, _, hc⟩ := (PeriodCompact.tube period_pos 1).slip_cv hx
  exact ⟨_, phase_of hx m hc⟩

/-- Can synchronize phase for an entire translated window. -/
theorem phase_shift (τ : ℋ ℝ) :
    ∃ r : ℝ, ∀ (x : ℋ (X 4)) (y : X 4), Ev (x ∈ tube 1) →
      Cv (x + X.cons (r - τ) 0) y → Phase x y := by
  obtain ⟨m, r, hc⟩ := slip_window period_pos τ
  exact ⟨r, fun _ _ hx h => phase_of hx m (hc _ _ h)⟩

/-! ## Compact metric range -/

/-- Values in a compact subset of the temporal cone. -/
def Firm (D : ℋ Zone) (g : ℋ TenF) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ D) → ∃ b : Ten ℝ, Temporal (unpack b) ∧ Cv (g x) b

variable {D D' : ℋ Zone} {g g' : ℋ TenF}

namespace Firm
omit [Epoch] [Ladder] [Env]
variable (h : Firm D g)
include h

theorem mono (hsub : Ev (D' ⊆ D)) : Firm D' g :=
  fun x hx => h x ((hsub.and hx).mono fun hh => hh.1 hh.2)

theorem near {S : Scale} {a : ℝ} (hd : (View.of S D).Bd a (g' - g)) (ha : a < 0) :
    Firm D g' := by
  intro x hx
  obtain ⟨b, ht, hc⟩ := h x hx
  exact ⟨b, ht, hc.perturb_bd (hd.of_val x hx) ha⟩

theorem temporal : Ev (∀ x ∈ D, Temporal (tensor g x)) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨b, ht, hc⟩ := h x hx
  have nh := shelf_nhds (lt_add_one _) ⟨ht, le_rfl⟩
  exact Ev.mono (hc nh) fun hb => hb.1

theorem size (hx : Ev (x ∈ D)) : ordinary.Dom (temporalSize (tensor g x)) 1 := by
  obtain ⟨b, ht, hc⟩ := h x hx
  exact ((hc.post continuous_unpack.continuousAt).post ht.temporalSize_cont).dom

theorem uniform :
    ∃ C : ℝ, Ev (∀ x ∈ D, temporalSize (tensor g x) ≤ C) := by
  obtain ⟨C, _, hc⟩ := Gauge.Dom.uniform_ordinary_one
    (x := fun x => temporalSize (tensor g x)) (p := (· ∈ D)) (fun _ => h.size)
  exact ⟨C, hc.mono fun h x hx => (le_abs_self _).trans (h x hx)⟩

end Firm

theorem ref_red : refS.Red refG Δ κ root := by
  let := Env.ready
  have hv : Cv station.v.κ flatStation.v.κ :=
    Env.cvg.rates.post (continuous_apply 0).continuousAt
  have hv' := tendsto_nhds_unique (hv.congr_ev Env.k_station) tendsto_const_nhds
  rw [← hv', ← Env.period]
  exact Env.flat.bg.red

theorem ref_temporal (hy : y ∈ tube 1) : Temporal (unpack (refG y)) :=
  (ref_red.good y hy).temporal

theorem stat_firm : Firm (tube 1) statG := by
  intro x hx
  obtain ⟨y, h⟩ := phase hx
  exact ⟨_, ref_temporal h.mem, h.metric.val⟩

theorem stat_sym (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym (Station.nearLevel cfg) statG x 1 1 :=
  (phase hx).choose_spec.metric.sym

omit [Env] in
theorem near_high : 102 ≤ Station.nearLevel cfg ∧ root / 7 ≤ Station.nearLevel cfg := by
  unfold Station.nearLevel cfg
  dsimp only
  price only

/-! ## Guards and barrier stability -/

open Wedge

section
omit [Epoch] [Ladder] [Env]

/-- The second form dominates the first on vectors (narrower cones). -/
def Narrows (m n : Mat 4) : Prop :=
  ∀ v, m.bil v v ≤ n.bil v v

namespace Narrows

variable {m n : Mat 4}

theorem refl (m) : Narrows m m := fun _ => le_rfl

theorem of_pd (h : (n - m).PosDef) : Narrows m n := by
  intro v
  simpa only [Mat.sub_bil, sub_nonneg] using h.nonneg v

theorem pull (h : Narrows m n) (A : Mat 4) : Narrows (m.pull A) (n.pull A) := by
  intro v
  rw [Mat.pull_bil, Mat.pull_bil]
  apply h

theorem future (h : Narrows m n) {v} (hv : Future n dtCov v) : Future m dtCov v :=
  ⟨(h v).trans hv.1, hv.2⟩

theorem ham (h : Narrows m n) (hm : Temporal m) (hn : Temporal n)
    {q : X 3} (hq : q ≠ 0) : Ray.ham n 0 q ≤ Ray.ham m 0 q := by
  have hr := (Ray.radicand_zero_pos hn).mpr hq
  have hf : Future n dtCov (X.cons 1 (Ray.speed n 0 q)) := by
    unfold Ray.speed
    have ho : 1 = Ray.clock n 0 q * Ray.vel n 0 q 0 := by
      rw [Ray.clock_eq hn, inv_mul_cancel₀ (Ray.vel_pos hn hr).ne']
    rw [ho, X.cons_smul, X.cons_tail]
    exact (Ray.future_vel hn le_rfl q).smul (Ray.clock_pos hn hr).le
  simpa only [Ray.dot_speed hn hr, mul_zero, sub_zero] using
    Ray.ham_support hm (h.future hf) q

theorem guards (h : Narrows m n) (hn : Temporal n)
    {d : Drum} {δ : ℝ} {y : X 4} (hg : d.GuardsAt δ m y) : d.GuardsAt δ n y where
  temporal := hn
  radial he v hv hf := hg.radial he v hv (h.future hf)
  graphs := by
    intro hy w hw s hs g hpos
    refine (hg.graphs hy w hw s hs hpos).trans ?_
    apply add_le_add (neg_le_neg _) le_rfl
    refine h.ham hg.temporal hn (neg_ne_zero.mpr ?_)
    intro he
    simpa using congrFun he 0

end Narrows

end

section
omit [Ladder] [Env]
variable [Cur] {C b : ℝ} (h : WedgesAt C) (hb : b ∈ levels)
include h hb

private theorem work_barrier {y : X 4} (hf : y ∈ frontier (work b)) {m : Mat 4}
    (hm : Temporal m) (hd : dist m (station.G .inner y) ≤ rimDelta / C) :
    Aug.Barrier (work b) m y := by
  have hy := (h.work b hb).closed.frontier_subset hf
  have hr := h.reg y trivial
  have he := hy.2.eq_or_lt.resolve_right fun lt =>
    (mem_frontier_iff_notMem_interior hy).mp hf ((h.work_interior_iff hb hy).mpr lt)
  refine ⟨_, hr.diff le_top, ?_, ?_⟩
  · rw [he]
    exact eventually_mem_nhdsWithin.mono fun _ hz => hz.2
  · exact fun v hv => h.work_speed hb hy he hm hd (by simpa using hv.2) hv.future

abbrev Guarded (g : TenF) (r : ℝ) : Prop :=
  (play chart r).Guards (pullMetric chart (tensor g)) (play chart r).wedge

private theorem safe_of {f t : TenF} (ht : Guarded t b)
    (hn : ∀ x ∈ wedge b, Narrows (tensor t x) (tensor f x))
    (hf : ∀ x ∈ work b, Temporal (tensor f x))
    (hd : ∀ x ∈ work b, dist (tensor f x) (station.G .inner x) ≤ rimDelta / C) :
    Safe f b := by
  have hg : Guarded f b := by
    obtain ⟨c, hc, hguards⟩ := ht
    refine ⟨c, hc, fun x hx => ?_⟩
    have hx' : chart x ∈ wedge b := (wedge_def b).symm ▸ mem_image_of_mem _ hx
    have hp := h.near.reg (x 0) trivial
    have hv := (h.fits h.near).valid (x 0)
    have hchart : Ray.ChartAt 0 chart x :=
      ⟨Source.chart_reg hp hv, .of_forall (Source.chart_time _), (Source.chart_det hp hv).ne'⟩
    exact ((hn _ hx').pull _).guards
      (hchart.temporal (hf _ ((h.level _ hb).subset hx'))) (hguards _ hx)
  refine ⟨hg, ?_, ?_⟩
  · rw [wedge_def]
    intro x hx
    exact Aug.barrier_chart hx (h.near.reg _ trivial) ((h.fits h.near).valid _)
      (fun _ hy _ => Drum.Guards.barrier_wedge (h.play h.near _ hb).sturdy.toSound hg hy)
  · intro x hx
    have hx' := (h.work _ hb).closed.frontier_subset hx
    exact work_barrier h hb hx (hf x hx') (hd x hx')

end

/-! ## Two scales

A fixed intermediate scale is enough for all the thinness estimates. At
this scale any negative power of K is negligible; conversely the raw
template derivatives have very small power growth in it up to the high
orders of interest.
-/

abbrev ζ : Scale := rimDeltaJump.scale
abbrev Z (D : ℋ Zone) := View.of ζ D

section
omit [Ladder] [Env]

theorem δscale : ζ.Mag (-1) rimDelta := by
  have h : ζ.Mag (-1) ζ.val⁻¹ := by dominance only
  exact h.congr (.all (by intro; rw [rimDeltaJump.scale_eq, inv_inv]))

variable {E : Type} [NormedAddCommGroup E] {f : ℋ (X 4 → E)} {b : ℝ}

theorem smaller_bd (h : (V D).Bd b f) (hb : b < 0) (c : ℝ) :
    (Z D).Bd c f := by
  refine View.bd_of.mpr fun x hx => Scale.Bd.of_le ?_
  simp only [ζ, RimJump.scale_eq]
  dominance only [rimDeltaJump.pos, rimDeltaJump.mag, h.of_val x hx, hb]

theorem smaller_low [NormedSpace ℝ E] {n : ℕ} (h : (V D).Low n b f)
    (hb : b < 0) (c : ℝ) : (Z D).Low n c f :=
  .intro (fun x hx => h.uc x hx) fun w hw => smaller_bd (h.jet w hw) hb c

end

/-- Close enough to the station to have uniform outflow speed at the rim. -/
def Aligned (D : ℋ Zone) (g : ℋ TenF) : Prop :=
  (Z D).Bd (-3) (g - statG)

namespace Aligned

variable (h : Aligned D g)
include h

theorem firm (hd : Ev (D ⊆ tube 1)) : Firm D g :=
  (stat_firm.mono hd).near h (by norm_num)

theorem close :
    Ev (∀ x ∈ D, dist (tensor g x) (station.G .inner x) ≤ rimDelta / geomConst) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  have hx' : Ev (‖(g - statG) x‖ ≤ rimDelta / geomConst) := by
    dominance only [rimDeltaJump.pos, δscale, geom_pos, View.bd_of.mp h x hx]
  evt [hx'] with h
  rw [dist_eq_norm]
  simpa only [← norm_unpack] using! h

omit h [Ladder] [Env] in
theorem of_bd {b : ℝ} (h : (V D).Bd b (g - statG)) (hb : b < 0) : Aligned D g :=
  smaller_bd h hb _

omit h in
theorem safe (h : Aligned (work r) g) (hr : Level r)
    (hf : Ev (Guarded g' r))
    (hn : Ev (∀ x ∈ wedge r, Narrows (tensor g' x) (tensor g x))) :
    Ev (Safe g r) := by
  evt [geom, hr, hf, hn, (h.firm tubeD).temporal, h.close] with hg hb hf hn ht hd
  exact safe_of hg hb hf hn ht hd

end Aligned

/-- Estimates on a regular template at the rim scale. -/
structure Mild (D : ℋ Zone) (g : ℋ TenF) : Prop where
  high : (Z D).Low (through + 2) (0.09 * α) g
  close : (Z D).Low 102 (-3) (g - statG)

namespace Mild
variable (h : Mild D g)
include h

omit [Ladder] [Env] in
theorem aligned : Aligned D g := h.close.bd

omit [Env] in
theorem phase_cv (hx : Ev (x ∈ D)) (hp : Phase x y) :
    CvJet 102 g x refG y := by
  have hstat : CvJet 102 statG x refG y :=
    hp.metric.lower (by exact_mod_cast near_high.1)
  exact hstat.perturb_scale (View.low_of.mp h.close x hx) (by dominance! only)

theorem sym (hx : Ev (x ∈ D)) (ht : Ev (x ∈ tube 1)) :
    ordinary.Sym 102 g x 1 1 :=
  (h.phase_cv hx (phase ht).choose_spec).sym

omit [Ladder] [Env] in
theorem mono (hd : Ev (D' ⊆ D)) : Mild D' g :=
  ⟨h.high.restrict (View.of_sub hd), h.close.restrict (View.of_sub hd)⟩

omit [Ladder] [Env] in
theorem near {b : ℝ} (hd : (V D).Low (through + 2) b (g' - g)) (hb : b < 0) :
    Mild D g' where
  high := h.high.of_sub (smaller_low hd hb _)
  close := .sub_trans ((smaller_low hd hb _).lower (by price only)) h.close

end Mild

/-- In particular the raw template meets these bounds. -/
theorem pretop_mild : Mild (work 80) pretop where
  high := Env.raw.high.mono (by price only) (by price only)
  close := Env.raw.low.mono (by decide) (by norm_num)

/-! ## Reference stability for regular template operators -/

abbrev red [Cur] (g : TenF) := bg.eWave g
abbrev consOp [Cur] (g : TenF) := bg.cWave g

theorem bg_data : Ev (COn ⊤ bg.data (tube 1)) := by
  evt [bg_smooth] with h
  intro x hx
  exact Frozen.data_cAt ((h x hx).lower le_top) (.const _) (.const _)

theorem Phase.data_cv (hp : Phase x y) :
    CvJet 100 bg.data x refS.data y := by
  apply Frozen.data_cvJet hp.settings
  · rw [ref_lam]
    exact CvJet.const cv_const
  · rw [ref_f]
    exact CvJet.const cv_const

/-- Setup for HFMax stability through a regular domain. -/
structure Scene (D : ℋ Zone) (g : ℋ TenF) : Prop extends Mild D g where
  district : District D
  smooth : Ev (COn ⊤ g D)
  barrier : Ev (∀ x ∈ frontier D, Aug.Barrier D (tensor g x) x)

theorem scenes (hr : Level r) (hm : Mild (work r) g)
    (hs : Ev (COn ⊤ g (work r))) (hsafe : Ev (Safe g r)) :
    Scene (work r) g ∧ Scene (wedge r) g := by
  have hw : Ev (COn ⊤ g (wedge r)) := by
    evt [hs, hr.sub] with hs he
    intro x hx
    exact hs x (he hx)
  exact ⟨⟨hm, hr.D, hs, hsafe.mono fun h => h.out_work⟩,
    ⟨hm.mono hr.sub, hr.W, hw, hsafe.mono fun h => h.out_wedge⟩⟩

namespace Scene

variable (h : Scene D g)
include h

theorem firm : Firm D g := h.aligned.firm h.district.sub

theorem temporal : Ev (∀ x ∈ D, Temporal (tensor g x)) := h.firm.temporal

theorem sym (hx : Ev (x ∈ D)) : ordinary.Sym 102 g x 1 1 :=
  h.toMild.sym hx ((h.district.sub.and hx).mono fun h => h.1 h.2)

variable {ι : Type} [Fintype ι] {A : ℋ (Wave.LinearEq ι)}

private theorem regular (hp : Ev (∀ x, (A x).p = wp (g x))) (hs : Ev (COn ⊤ A D)) :
    Ev (HFMax.Regular D A) := by
  evt [h.district.domain, hp, hs, h.temporal, h.barrier] with hd hp hs ht hb
  refine ⟨hd, hs, ?_, ?_⟩
  · intro x hx
    rw [hp]
    exact wp_good (ht x hx)
  · intro x hx
    rw [hp]
    have ht := ht x (hd.closed.frontier_subset hx)
    obtain ⟨f, hf, he, hl⟩ := hb x hx
    exact ⟨f, hf, he, fun v hv => hl v (ht.wpOf_timelike.mp hv)⟩

theorem regular_red : Ev (HFMax.Regular D (red g)) := by
  refine h.regular (.all (fun _ => rfl)) ?_
  evt [h.smooth, h.temporal, h.district.sub, bg_data] with hs ht he ha
  intro x hx
  exact Frozen.eWave_cAt ((hs x hx).lower le_top) (ht x hx) (ha x (he hx))

theorem regular_c : Ev (HFMax.Regular D (consOp g)) := by
  refine h.regular (.all (fun _ => rfl)) ?_
  evt [h.smooth, h.temporal, h.district.sub, bg_smooth] with hs ht he ha
  intro x hx
  exact Frozen.cWave_cAt ((hs x hx).lower le_top) (ht x hx) ((ha x (he hx)).lower le_top)

variable {k : ℕ} {γ : ℋ ℝ} {c : ℝ}

private theorem stable [DecidableEq ι] {R : Wave.LinearEq ι}
    (hr : Ev (HFMax.Regular D A))
    (hk : 10 ≤ k) (hc : Cv γ c) (hR : Wave.UpperRate R k c)
    (hp : ∀ y, (R y).p = wp (refG y))
    (hcv : ∀ (x : ℋ (X 4)) y, Ev (x ∈ D) → Phase x y → CvJet 100 A x R y) :
    HFMax.Stable D A k γ := by
  obtain ⟨C, hC, hcone⟩ := h.district.cones
  refine ⟨hr, ⟨_, inv_pos.mpr (zero_lt_one.trans_le hC), hcone⟩, hk, R, c, ?_, ?_, hc, hR⟩
  · intro y hy
    rw [hp]
    exact wp_good (ref_temporal hy)
  · intro τ
    obtain ⟨r, he⟩ := phase_shift τ
    exact ⟨r, fun x y hx hey => hcv x y hx <| he x y
      ((h.district.sub.and hx).mono fun h => h.1 h.2) hey⟩

/-- HFMax stability for reduced waves. Three ranges of order/growth, including a small
positive rate for orders slightly below root, as needed later for deep solves. -/
theorem stable_red (hk : 10 ≤ k) (hc : Cv γ c)
    (hr : (root + 1 ≤ k ∧ 0 ≤ c) ∨ 1 ≤ c ∨ (root ≤ k + 500 ∧ 1000 * κ ≤ c)) :
    HFMax.Stable D (red g) k γ := by
  refine h.stable (R := refS.eWave refG) h.regular_red hk hc ?_ (fun _ => rfl)
    (fun _ _ hx hp => Frozen.eWave_cvJet (h.phase_cv hx hp)
      (ref_temporal hp.mem) hp.data_cv)
  have he := ref_red.e_like
  rcases hr with hh | hh
  · exact (ref_red.reduced he (by exact_mod_cast hh.1)).mono (by price only [hh.2])
  apply (ref_red.e_rate he (by price only [hk])).mono
  rcases hh with hh | ⟨h₁, h₂⟩
  · price only [hh, hk]
  have : 1 / κ - 501 ≤ (k : ℝ) - 1/2 := by price only [ref_red.window, h₁]
  calc
    _ ≤ (1 / κ - 501) * (-κ + 0.02 * κ^2) - -1 := by
      apply sub_le_sub_right
      exact mul_le_mul_of_nonpos_right this (by price only)
    _ ≤ 1000 * κ := by price only
    _ ≤ _ := h₂

theorem stable_c (hk : 10 ≤ k) (hc : Cv γ c) (hc0 : 0 ≤ c) :
    HFMax.Stable D (consOp g) k γ :=
  h.stable h.regular_c hk hc
    ((ref_red.constraint ref_red.c_like (by price only [hk])).mono (by price only [hc0]))
    (fun _ => rfl)
    (fun _ _ hx hp => Frozen.cWave_cvJet ((h.phase_cv hx hp).lower (by norm_num))
      (ref_temporal hp.mem) hp.settings)

end Scene

/-! ## Regularity and local identities on closed domains

We need estimates even through corners. Fields often agree on one domain,
or even as germs locally, requiring estimates for just one of them there.
Equality on a district determines all fixed derivatives, e.g. by CK
extension: the same extension is obtained, retaining jets.
-/

section
omit [Ladder] [Env]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f f' : ℋ (X 4 → E)}

/-- Smooth in the sense of every fixed order. -/
abbrev Soft (D : ℋ Zone) (f : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ D) → UCAt ⊤ f x

omit [Epoch] in
theorem soft_of (h : Ev (COn ⊤ f D)) : Soft D f :=
  fun _ hx => UCAt.of_ev ((h.and hx).mono fun h => h.1 _ h.2)

namespace Soft
omit [Epoch]

theorem restrict (h : Soft D f) (hd : Ev (D' ⊆ D)) : Soft D' f :=
  fun _ hx => h _ ((hd.and hx).mono fun h => h.1 h.2)

theorem add (h : Soft D f) (h' : Soft D f') : Soft D (f + f') :=
  fun _ hx => (h _ hx).add (h' _ hx)

theorem ev (h : Soft D f) (n : ℕ) : Ev (COn n f D) :=
  Ev.forall_imp.mpr fun x hx => h x hx n le_top

theorem sub (h : Soft D f) (h' : Soft D f') : Soft D (f - f') :=
  fun _ hx _ hn => ((h _ hx _ hn).and (h' _ hx _ hn)).mono fun h => h.1.sub h.2

end Soft

/-- Extension from a closed domain, respecting the past. -/
abbrev spread [CompleteSpace E] (D : Zone) (f : X 4 → E) : X 4 → E :=
  (Harbor.bestPast D).extend f

theorem District.valid (h : District D) : Ev (Harbor.bestPast D).Valid :=
  (h.safe (S := K)).1

variable [CompleteSpace E]

namespace District

variable (h : District D)
include h

theorem zero_null (hf : Soft D f) (he : Ev (EqOn f 0 D)) :
    (V D).Null f := by
  intro n b
  refine .intro (fun x hx => (hf x hx).lower le_top) ?_
  intro w _
  refine View.bd_of.mpr fun x hx => Scale.Bd.zero.congr ?_
  evt [h.valid, hf.ev w.length, he, hx] with hv hf he hx
  have hz : (Harbor.bestPast D).extend f = 0 :=
    funext fun _ => hv.extend_zero_if fun _ hy => he hy.1
  rw [← hv.extend_pds (fun y hy => hf y hy.1) hx w le_rfl, hz]
  exact (pds_zero w).symm

theorem eq_null (hf : Soft D f) (hf' : Soft D f') (he : Ev (EqOn f f' D)) :
    (V D).Null (f - f') :=
  h.zero_null (hf.sub hf') (he.mono fun h _ hx => sub_eq_zero.mpr (h hx))

theorem spread_eq : Ev (EqOn (spread D f) f D) :=
  h.valid.mono fun h _ hx => h.extend_eq f hx

theorem spread_smooth (hs : Ev (COn ⊤ f D)) :
    Ev (COn ⊤ (spread D f) univ) :=
  (h.valid.and hs).mono fun h _ _ => h.1.extend_cAt (fun y hy => h.2 y hy.1)

theorem spread_periodic (hp : Ev (Periodic f Δ)) :
    Ev (Periodic (spread D f) Δ) := by
  evt [h.valid, h.echo, hp] with hv he hp
  exact hv.extend_periodic (fun y => (he y).to_iff) hp

theorem spread_low {n : ℕ} {c : ℝ} (hf : (V D).Low n c f) :
    (View.all K _).Low n c (spread D f) :=
  hf.ck_extend h.safe View.picks_access

theorem spread_band {n : ℕ} {b c : ℝ} (hf : (V D).Band n b c f) :
    (View.all K _).Band n b c (spread D f) :=
  hf.ck_extend h.safe View.picks_access

end District
end

/-! ## Clear zone

To relate the nominal metric to the uncut metric, we will need
clearance from the axis even at some polynomial distances (smaller
than the clearances needed for the sensor reading). Here we check
the margins, in particular when stepping the very small final
smoothing distance.
-/

abbrev sep [Cur] (x : X 4) := (drum 95).rel (chartInv x)

/-- Axis separation as in `uncut`, but phrased in powers. -/
def Clear (x : ℋ (X 4)) : Prop :=
  K.Lo (-α * p / 10) (sep x)

omit [Ladder] [Env] in
theorem clear_uncut (hx : Ev (x ∈ uncut)) : Clear x :=
  Scale.Lo.of_ge (hx.mono fun h => h.2)

theorem patch_lo (hx : Ev (x ∈ readPatch)) : K.Lo 0 (sep x) :=
  (Env.wedges.off_actual x).mp (Env.patch.off x hx)

theorem patch_uncut : Ev (readPatch ⊆ uncut) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  exact Ev.and ((lv60.patch.and hx).mono fun h => h.1 h.2)
    (show Ev (K.val ^ (-α * p / 10) ≤ ‖sep x‖) by dominance only [patch_lo hx])

omit [Epoch] [Ladder] [Env] in
private theorem sep_small (d : Drum) (hw : Weights d.b)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hl : ∀ i, b ≤ αs d.b i)
    {y : X 4} {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) (hρ : d.ρ y ≤ s) (hv : |d.v y| ≤ s) :
    ‖d.rel y‖ ≤ s ^ b := by
  have hρ0 : 0 ≤ d.ρ y := hw.rho_nonneg _
  have ht := Real.rpow_nonneg hs0.le b
  rw [← X.cons_tail (d.rel y), X.norm_cons]
  change max |d.v y| ‖d.θ y‖ ≤ s ^ b
  refine max_le (hv.trans ?_) ((pi_norm_le_iff_of_nonneg ht).mpr fun i => ?_)
  · calc
      s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hs0 hs hb.2
  · calc
      _ ≤ d.ρ y ^ αs d.b i := hw.coord_le _ i
      _ ≤ s ^ αs d.b i := Real.rpow_le_rpow hρ0 hρ (hw i).1.le
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hs0 hs (hl i)

private theorem weights : Weights rates ∧ ∀ i, α/2 ≤ αs rates i := by
  have hn (i : Fin 2) : |αs rates i - α| < α ^ 3 := Env.weights.near i
  constructor
  · intro i
    rcases abs_lt.mp (hn i) with ⟨hl, hu⟩
    constructor <;> price only [hl, hu]
  · intro i
    price only [(abs_lt.mp (hn i)).1]

theorem Clear.size (h : Clear x) : Ev (K.val ^ (-0.399 * p) ≤ Splice.size (chartInv x)) := by
  unfold Clear at h
  have hlo : Ev ((K.val ^ (-0.399 * p)) ^ (α/2) < ‖sep x‖) := by dominance only [h]
  have hu : Ev ((K.val ^ (-0.399 * p)) ≤ 1) := by dominance only
  evt [hlo, hu] with hl hu
  by_contra! hn
  apply not_le.mpr hl
  have hb : α/2 ∈ Icc (0 : ℝ) 1 := by constructor <;> price only
  exact sep_small (drum 100) weights.1 hb weights.2 (Real.rpow_pos_of_pos K.pos _) hu
    ((le_max_left _ _).trans hn.le) ((le_max_right _ _).trans hn.le)

variable {z : ℋ (X 4)}

private theorem inv_bd {b : ℝ} (h : K.Bd b (z - x)) :
    K.Bd b (chartInv z - chartInv x) := by
  have hl : Ev (‖chartInv z - chartInv x‖ ≤ geomConst * ‖z-x‖) := by
    evt [geom] with hg
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hg.fits hg.near).inv_lip z x
  dominance only [h, hl, geom_pos]

theorem Clear.near (h : Clear x) (hz : K.Bd (-α * p) (z - x)) : Clear z := by
  have hl : Ev (‖sep x - sep z‖ ≤ ‖chartInv z - chartInv x‖) := by
    refine Ev.all ?_
    intro
    unfold sep Drum.rel
    rw [norm_sub_rev, sub_sub_sub_cancel_right, ← X.tail_sub]
    exact X.norm_tail_le _
  unfold Clear at h ⊢
  dominance only [h, hl, inv_bd hz]

theorem Clear.room (h : Clear x) (hx : Ev (x ∈ wedge 60)) (hz : K.Negl (z - x)) :
    Ev (z ∈ Wpunct 68) := by
  have hd : K.Negl (chartInv z - chartInv x) := fun b => inv_bd (hz b)
  unfold Clear at h
  have he : Ev (‖chartInv z - chartInv x‖ ≤
      (68-60) * rimDelta / geomConst * ‖sep x‖ ^ (2 * cfg.N)) := by
    dominance only [hd, h, rimDeltaJump.mag, rimDeltaJump.pos, geom_pos,
      show (0 : ℝ) < 68-60 by norm_num]
  evt [geom, lv60, lv68, hx, h.ne_zero, he] with hg h₁ h₂ hx hn he
  apply ((hg.level _ h₂).punct_mem z).mpr
  have hr := hg.pair hg.near hg.near 60 h₁ 68 h₂ (by norm_num) (.inl rfl)
  exact hr.margin (chartInv x) ⟨((hg.level _ h₁).wedge_mem x).mp hx, sub_ne_zero.mp hn⟩
    (Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le he))

theorem Clear.local_eq (h : Clear x) (hx : Ev (x ∈ wedge 60))
    (he : ∀ z : ℋ (X 4), Ev (z ∈ Wpunct 68) → Clear z → Ev (g z = g' z)) :
    Ev (g =ᶠ[𝓝 x] g' ∧ narrow g =ᶠ[𝓝 x] narrow g') := by
  have hb : Ev (EqOn g g' (Metric.ball x glossRad)) := by
    refine Ev.forall_imp.mpr fun z hz => ?_
    have hl : Ev (‖z-x‖ ≤ glossRad) := hz.mono fun hh => by
      rw [← dist_eq_norm]
      exact hh.le
    have hn : K.Negl (z-x) := by dominance only [hl, glossRad_negl]
    exact he z (h.room hx hn) (h.near (hn _))
  exact hb.mono fun hb => ⟨hb.eventuallyEq_of_mem (Metric.ball_mem_nhds _
    (sq_pos_of_pos (Real.exp_pos _))), narrow_local hb⟩

omit [Ladder] [Env] in
theorem uncut_wedge : Ev (uncut ⊆ wedge 60) := .all fun hx => hx.1

theorem uncut_null {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {b : ℝ} (hf : (V (wedge 60)).Cap b f)
    (hz : ∀ x : ℋ (X 4), Ev (x ∈ wedge 60) → Clear x → K.Negl (f x)) :
    (V uncut).Null f := by
  intro n c
  refine .intro (fun x hx => ((hf.restrict (View.of_sub uncut_wedge)).uc x hx).lower le_top) ?_
  intro w _
  refine View.bd_of.mpr fun x hx => ?_
  have h := clear_uncut hx
  exact (lv60.W.reg (S := K)).local_negl (α * p) hf (hx.mono fun hx => hx.1)
    (fun z hz' hnear => hz z hz' (h.near (by rwa [neg_mul]))) w c

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity

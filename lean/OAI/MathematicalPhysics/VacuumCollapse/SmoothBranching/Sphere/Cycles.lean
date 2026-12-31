module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stationary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cadence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.TwinTest.TwinTest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Flash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStatPlan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI

/-!
# Cycle preparation

First, analytic conditions on stationary models. Then we specify
what crossing cycles are needed, and give a scheduling argument to
get them from the steering families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
@[expose] public section
open scoped VacuumCollapse.Extensions.Matrix

/-!
## Analytic station conditions

A station should have sharp propagation rates for the short compact
cycle, and should also meet a common damping budget (possibly much less
stringent). It should be gas regular for a once-and-for-all fixed cap.
Furthermore we need nonzero Ricci through a whole band: after realization
as vacuum, the defective limit of Ricci curvature through the band will
allow uses of non-symmetry.

At fixed budgets and band, on exact CSS solutions, these are open
conditions. We'll apply this several times. The last coordinate change
is singular in the limit: instead of trying to control how it affects
our neighborhood sizes we observe it preserves the tests themselves.
-/

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Ultra Cyl Render Damping
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

/-- Ricci curvature through the band. -/
def Gleams (g : Fabric) : Prop :=
  ∀ z, rad (sp z) ∈ Icc 0.098 0.2035 → Coord.ricci (met g) (ofI z) ≠ 0

structure Tuneful (k : ℕ) (κ : ℝ) (y : Seed) : Prop where
  gentle : Gentle k y.1
  softI : Calm (1.004 * κ) (gi y.1) coreI
  softD : Calm (0.0008 * κ) (gd y.1) coreD
  reg : GasReg (cut 0.206) 1 y
  gleams : Gleams y.1

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {x : P} {n k : ℕ}

/-! ### Brightness -/

private def sectionK : Set (V 4) :=
  (fun w => ofI (tx 0 w)) '' {w : V 3 | rad w ∈ Icc 0.098 0.2035}

private lemma compact_sectionK : IsCompact sectionK :=
  ((isCompact_rad_le 0.2035).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) (fun _ hz => hz.2)).image
      (contDiff_ofI.continuous.comp
        ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)))

private lemma gleams_of_section {g : Fabric} (hc : IsCSS g)
    (h : ∀ z ∈ sectionK, Coord.ricci (met g) z ≠ 0) : Gleams g := by
  intro z hz he
  apply h _ ⟨sp z, hz, rfl⟩
  let c := Real.exp (-z 0)
  have a : (fun y => met g (c • y)) = met g :=
    congrArg met (hc c (Real.exp_pos _))
  have e := Coord.ricci_comp_smul (met g) c (ofI (tx 0 (sp z)))
  have b : c • ofI (tx 0 (sp z)) = ofI z := by
    dsimp [c]
    rw [← ofI_shift, zero_sub, neg_neg, tx_sp]
  rwa [a, b, he, smul_zero] at e

private def contract (r : T4 4) : Mat 4 4 :=
  Matrix.of fun j l => ∑ i, r i j i l

private lemma continuous_contract : Continuous contract := by
  refine continuous_pi fun j => continuous_pi fun l => ?_
  change Continuous (fun r : T4 4 => ∑ i, r i j i l)
  fun_prop

lemma RegAt.stable_gleams {g : P → Fabric} (h : RegAt n g x)
    (hn : 2 ≤ n) (hb : Good (g x)) (hgl : Gleams (g x)) :
    ∀ᶠ y in 𝓝 x, Gleams (g y) := by
  suffices hs : ∀ᶠ y in 𝓝 x, ∀ z ∈ sectionK, Coord.ricci (met (g y)) z ≠ 0 by
    filter_upwards [hs, h.eventually] with y hy hr
    exact gleams_of_section hr.css hy
  refine compact_sectionK.eventually_all fun z hz => ?_
  have hne : Coord.ricci (met (g x)) z ≠ 0 := by
    obtain ⟨w, hw, rfl⟩ := hz
    apply hgl
    rwa [sp_tx]
  have hz0 : z ∈ X := by obtain ⟨_, _, rfl⟩ := hz; exact ofI_ne _
  have tr := (tendsCAt_met ((h.of_le hn).tends_cd z hz0)).riemannUp
    (k := 0) (by decide) (hb _ hz0).det_ne
  have tc := (continuous_contract.tendsto _).comp tr.tendsto
  exact tc.eventually (eventually_ne_nhds hne)

lemma Tuneful.lower {κ : ℝ} {y : Seed} (h : Tuneful n κ y)
    (hk : k ≤ n) : Tuneful k κ y := { h with gentle := h.gentle.of_le hk }

private lemma shrink {ν : ℝ} {g : Bichar.Met} {K} (h : Calm ν g K) :
    ∃ v < ν, Calm v g K := by
  obtain ⟨b, ⟨bp, bl⟩, C, hm⟩ := h
  obtain ⟨v, bv, vl⟩ := exists_between bl
  exact ⟨v, vl, b, ⟨bp, bv⟩, C, hm⟩

lemma SeedAt.stable_tuneful [TransferAPI] [UpgradeAPI] {κ : P → ℝ} {f : P → Seed}
    (h : SeedAt 1 n f x) (hn : coreLevel ≤ n)
    (hc : ContinuousAt κ x) (ht : Tuneful k (κ x) (f x)) :
    ∀ᶠ y in 𝓝 x, ExactSeed (cut 0.206) (f y) → Tuneful k (κ y) (f y) := by
  have hn2 : 2 ≤ n := le_trans (by rw [coreLevel_eq, baseLevel_eq]; decide) hn
  obtain ⟨i, hi, hs⟩ := shrink ht.softI
  obtain ⟨d, hd, hr⟩ := shrink ht.softD
  have hb := ht.gentle.base
  filter_upwards [
      h.stable hn ht.reg, h.fst.stable_gentle hn2 ht.gentle,
      h.fst.stable_gleams hn2 hb.good ht.gleams,
      h.fst.stable_i hn2 hb hs, h.fst.stable_d hn2 hb hr,
      (continuousAt_const.mul hc).eventually (eventually_gt_nhds hi),
      (continuousAt_const.mul hc).eventually (eventually_gt_nhds hd)]
    with y hy hg hl hs hr hi hd he
  exact ⟨hg, hs.mono hi.le, hr.mono hd.le, hy he, hl⟩

end

/-!
## Crossing cycles of stationary models

As in Xe2 and Ae1. The construction will have two parts:

* Pick a compact family of effective cycles with prescribed **frozen**
  properties, with exact continuous symmetries. Assign effective outer
  caps at the starting point only.
* Then realize a crossing with matching caps for the actual spacetime.
  The period can be chosen arbitrarily large according to the whole
  compact family. The equations for the vacuum metric and the
  geometric transfer both use this.

Here we specify the first target precisely. The phase goes around
a single circle (length normalized to one); the path parameter
goes from -4 to 1 over the access and crossing.

We use two orders k and J: a high budget for realization, and the
generally lower order for sheet geometry and tuning. Both are fixed
before the angular-rate requests.
-/

open Set Filter Geometry Cyl World Damping Render DeckStat
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Sector geometry settings, including the pin locus. -/
structure Hall where
  ρ : ℝ
  rule : Sector.Rule
  δ : ℝ

namespace Hall

variable (H : Hall)

def locus := Neck.locus H.δ

def cage (creased : Bool) := Tuning.zone creased H.δ

def Valid : Prop := Sector.Base H.ρ H.rule H.locus

/-- Sectors, pin probes and I signals, to be passed on to the raw path. -/
structure Openings (g : Fabric) (h : Sheet) : Prop where
  round : Sector.Round H.ρ g
  wide : Sector.Wide H.ρ (gi g)
  sectors : Sector.I H.ρ H.rule h (gi g)
  cone : Sector.Cone H.ρ H.rule H.locus 0.202 g
  pin : Sector.Pin H.ρ H.locus 0.202 g h (gi g)
  release : Signal.HasRelease (gi g)

end Hall

/-- Anchor beacon. -/
def center : V 3 := (0.17 : ℝ) • Neck.north

def horizon (g : Fabric) := edge (ge g) rim stop

/-- Station used at the anchor. Supports the caps, matching with
the cylinder across the effective horizon at the future seam. -/
structure AnchorModel (k J : ℕ) (y : Seed) : Prop where
  strict : StrictEdge (ge y.1) rim stop J
  band : (horizon y.1).InShell 0.14 0.18
  clearance : Clearance (ge y.1) (horizon y.1).gap center
  caps (zone) : region (cut 0.206) ⊆ zone →
    ∀ᶠ B in atTop, ∃ P : Plan,
      P.Ready k zone (met y.1) (Gas.phys (Gas.light y.1 (y.2 ^ 2))) ∧
      P.B = B ∧
      ∀ t x, rad x = 1 → (horizon y.1).r t x = rad (ofDisk (P.a • x))

/-- Reserve for VI §21: a two-channel excursion at the station family.
These metrics needn't be marked jointly continuously. -/
def HasTwin (σ : Steer.Par → Seed) (anchor : Steer.Par) (K : Set Steer.Par) : Prop :=
  ∃ D : ℝ, 0 < D ∧
    ∃ F : (unitInterval × unitInterval) → Steer.Par, Continuous F ∧
      (∀ d, F (d, 0) = anchor) ∧ (∀ x, F x ∈ K) ∧
      (∀ d, Cal.TwinTest (ge (σ (F (d, 1))).1) d D) ∧
      (∀ d : unitInterval, ∃ y : unitInterval → V 3, Continuous y ∧ y 0 = center ∧
        ∀ t, Vertical (ge (σ (F (d, t))).1) (y t))

structure Cycles where
  /-- Parameters to realize, including those for twin excursions. -/
  K : Set Steer.Par
  hall : Hall
  seed : Steer.Par → Seed
  setting : ℝ → ℝ → Steer.Par
  /-- Rates and I sheet (needed during the crossing only). -/
  band : Tempo.Band
  sheet : ℝ → ℝ → Sheet

namespace Cycles

variable (c : Cycles)

def start : Steer.Par := c.setting (-4) 0

def g (r u : ℝ) : Fabric := (c.seed (c.setting r u)).1

structure Fine (k : ℕ) (x : Steer.Par) : Prop where
  smooth : SeedAt 1 k c.seed x
  sound : ∃ κ, Tuneful k κ (c.seed x)
  flash : Signal.HasFlash (ge (c.seed x).1) 0.137 0.183
  room : Signal.HasRoom (ge (c.seed x).1)

structure Valid (creased : Bool) (k J a S : ℕ) : Prop where
  large : 24 ≤ J
  budget : J + 5 ≤ k
  hall : c.hall.Valid
  continuous : Continuous (Function.uncurry c.setting)
  compact : IsCompact c.K
  even (r u) : c.setting r (-u) = c.setting r u
  periodic (r) : Function.Periodic (c.setting r) 1
  const (u) : c.setting (-4) u = c.start

  mem (r u) : c.setting r u ∈ c.K
  fine (x) : x ∈ c.K → c.Fine k x
  twin : creased = true → HasTwin c.seed c.start c.K

  anchor : AnchorModel k J (c.seed c.start)
  course {r} : r ∈ Tuning.path → ∀ u,
    Tuning.Course creased J (c.hall.cage creased) c.hall.locus center r (ge (c.g r u))

  stave {r} : r ∈ Icc (-1) 1 → Cadence.Stave J a S (c.g r) (c.sheet r) c.band
  openings {r} : r ∈ Icc (-1) 1 → ∀ u, c.hall.Openings (c.g r u) (c.sheet r u)
  rates {r} : r ∈ Icc (-1) 1 → ∀ u, Tuneful k (c.band.κ u) (c.seed (c.setting r u))

end Cycles

class CyclesAPI : Prop where
  exists_cycles (creased : Bool) (k J : ℕ) (h : 24 ≤ J) (h' : J + 5 ≤ k) :
    ∀ᶠ a in atTop, ∀ᶠ S in atTop, ∃ c : Cycles, c.Valid creased k J a S

/-! ### Chamber setups -/

structure Equipped (g : Fabric) : Prop where
  base : Base g
  cd : ContDiffOn ℝ 3 g X

def areaE : Set (V 4) := {z | 0.112 < rad (sp z)}

lemma open_areaE : IsOpen areaE :=
  isOpen_Ioi.preimage (continuous_rad.comp continuous_sp)

lemma sub_areaE : shell rim stop ⊆ areaE :=
  fun _ hx => lt_of_lt_of_le (by norm_num [rim]) hx.1

namespace Equipped

variable {g : Fabric}

lemma of_cd {k : ℕ} (hk : 3 ≤ k) (hb : Base g) (hc : IsCd k g) : Equipped g :=
  ⟨hb, fun _ hx => ((hc.contDiffAt hx).of_le (by exact_mod_cast hk)).contDiffWithinAt⟩

variable (h : Equipped g)
include h

lemma cd_two : ContDiffOn ℝ 2 g X := h.cd.of_le (by decide)

lemma live : Live g := h.base.good.live h.cd_two

lemma i : Geometry.Setup (gi g) 0 rim :=
  h.base.setup_i h.cd_two ⟨by norm_num [rim], by norm_num [rim]⟩

lemma e : Geometry.Setup (ge g) rim stop :=
  h.base.setup_e h.cd_two ⟨by norm_num [rim], by norm_num [rim]⟩
    ⟨by norm_num [stop], by norm_num [stop]⟩

lemma sliced_e (z : V 4) (hz : z ∈ areaE) : Sliced (ge g z) :=
  h.base.sliced_e (le_of_lt hz)

end Equipped

lemma steady_back (c : Ch) {g : Fabric} (h : IsCSS g) : SteadyMetric (back c g) := by
  intro t
  funext z
  have he : (fun x => g (Real.exp (c.sgn * t) • x)) = g := h _ (Real.exp_pos _)
  rw [Bichar.shift, back_shift, he]

/-- Composing a smooth family with a continuous schedule. -/
lemma SeedAt.continuous_e {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {j k : ℕ} {f : P → Seed} {x : P} (h : SeedAt 1 k f x)
    {ι : Type*} {l : Filter ι} {p : ι → P}
    (hj : j ≤ k) (hp : Tendsto p l (𝓝 x)) :
    TendsCOn j l (fun i => ge (f (p i)).1) (ge (f x).1) areaE := by
  have ht : TendsCOn j l (fun i => (f (p i)).1) (f x).1 X :=
    fun z hz => ((h.of_le hj).fst.tends_cd z hz).reindex hp
  exact fun z _ => tendsCOn_back (WithTop.coe_le_coe.mpr le_top) ht .e z trivial

/-! ### Some consequences -/

namespace Hall.Valid

variable {H : Hall} (h : H.Valid)
include h

lemma compact_cage (b : Bool) : IsCompact (H.cage b) := by
  cases b
  · exact Sector.Base.compact h
  · exact isCompact_annulus

lemma annular (b : Bool) : H.cage b ⊆ annulus := by
  cases b
  · intro x hx
    have hx' := Sector.Base.band h x hx
    exact ⟨le_trans (by norm_num [rim]) hx'.1, hx'.2.trans (by norm_num [stop])⟩
  · exact subset_rfl

lemma zone (b : Bool) : PinZone rim stop (H.cage b) :=
  ⟨h.compact_cage b, fun _ hz => h.annular b hz⟩

end Hall.Valid

namespace Cycles.Valid

variable {c : Cycles} {b : Bool} {k J a S : ℕ} (h : c.Valid b k J a S)
include h

lemma good (r u) : c.Fine k (c.setting r u) := h.fine _ (h.mem r u)

lemma gentle_of_mem {x} (hx : x ∈ c.K) : Gentle k (c.seed x).1 :=
  let ⟨_, s⟩ := (h.fine _ hx).sound
  s.gentle

lemma equipped_of_mem {x} (hx : x ∈ c.K) : Equipped (c.seed x).1 :=
  .of_cd ((by omega : 3 ≤ J + 5).trans h.budget)
    (h.gentle_of_mem hx).base (h.fine _ hx).smooth.fst.isCd

lemma equipped (r u) : Equipped (c.g r u) :=
  h.equipped_of_mem (h.mem r u)

lemma at_start (u) : c.g (-4) u = (c.seed c.start).1 := by rw [Cycles.g, h.const]

end Cycles.Valid

end

/-!
## Schedule of the stationary models

Here we combine the pace schedule for prescribed angular rates
(`Tempo`) and the tuning schedule for crossing the tangency
(`Geometry.Tuning`). We reduce the construction of the stationary
cycles to finding a single suitable family, as in Xe2.1.
The same family then takes care of access back to the anchor
(Xe2.2), using the homotopy prescription that is part of the
neck model.

It matters that the stationary family can be finalized *before*
the pace requests. In particular:

* the model data used for tuning (the "instrument") can be fixed
  even before preparing the family;
* the family only needs to meet the tuning tolerance and other
  geometric tests at small positive amplitudes, and the amplitude
  threshold needn't be uniform over primary settings.

This reflects the division of geometric tests into uniform lens /
neck modeling and local open conditions at each primary setting.
The primary setting itself is unrestricted, allowing the very
long plateau schedule.
-/

open Set Filter Geometry Cyl World Damping Render
open scoped Topology ContDiff Matrix.Norms.Elementwise

@[expose] public section

/-- Tuning specifications, including a compact-family neck model,
radial normalization, tolerance, and sector settings. The model retains all pages,
i.e., it may itself depend on the first knob (source split). -/
structure Instrument where
  model : ℝ → ℝ → Neck
  C : ℝ
  τ : ℝ
  hall : Hall

/-- Steered family and its I sheets and numerical predictions.
These are the final effective models (*after* stretching the neck). -/
structure Melody where
  seed : Steer.Par → Seed
  sheet : Steer.Par → Sheet
  κ0 : ℝ → ℝ
  cost : ℝ → ℝ

/-- Sheet and sector conditions for a crossing member. -/
structure Marked (H : Hall) (h : Steer.Par → Sheet) (p : Steer.Par) (g : Fabric)
    (κ : ℝ) : Prop where
  star : (h p).Star (gi g) κ (Tempo.rates (p.2.1 0) (p.2.2^2))
    (κ + p.2.2^2 * p.2.1 1) (p.2.2^2)
  cont : TendsCOn 1 (𝓝 p) (fun u => (h u).state) (h p).state {y | rad y.2 = 1}
  held : Cadence.Held (gi g) (h p)
  openings : ∀ ξ, (h p).Gentle (gi g) (-1) ξ → H.Openings g (h p)

namespace Melody

variable (m : Melody)

def g (p : Steer.Par) := (m.seed p).1

def rate (p : Steer.Par) := m.κ0 p.1 + p.2.2^2 * m.cost p.1

/-- Model conditions, over the tuning box, and more on its end faces.
For `marked`, we use only the smaller tuning interval. -/
structure Plays (H : Hall) (k J : ℕ) (p : Steer.Par) : Prop where
  smooth : SeedAt 1 k m.seed p
  tuned : Tuneful k (m.rate p) (m.seed p)
  flash : Signal.HasFlash (ge (m.g p)) 0.137 0.183
  room : Signal.HasRoom (ge (m.g p))
  shoulder : ∀ r ∈ Icc rim 0.16 ∪ Icc 0.18 stop, Radial (ge (m.g p)) r

  anchor : p.2.1 3 = 0 → p.2.1 2 = 0 → AnchorModel k J (m.seed p)
  marked : p.2.1 3 = 1 → |p.2.1 2| ≤ 0.5 → Marked H m.sheet p (m.g p) (m.rate p)

/-- Also fits the uniform model for tuning. -/
structure Performs (i : Instrument) (k J : ℕ) (a l d e : ℝ) : Prop where
  plays : ∀ p ∈ Tuning.box, m.Plays i.hall k J (a, knobs d e p, l)
  fits : ∃ c ∈ Icc 0.2 0.3, Tuning.Fits i.τ J (i.model d c) i.C
    (fun p => ge (m.g (a, knobs d e p, l)))

def Available (i : Instrument) (k J : ℕ) (a l : ℝ) : Prop :=
  ∀ d e, |d| ≤ 1/2 → |e| ≤ 1 → m.Performs i k J a l d e

structure Valid (i : Instrument) (k J : ℕ) : Prop where
  rate : Continuous m.κ0
  pos : ∀ a, 0 < m.κ0 a
  tiny : ∀ ε, 0 < ε → ∃ a ≥ 0, m.κ0 a < ε
  cost : Continuous m.cost
  ample (a) : ∀ᶠ p in 𝓝 a ×ˢ 𝓝[>] 0, m.Available i k J p.1 p.2

end Melody

namespace Encore

def dial (e l : ℝ) (q : ℝ × ℝ × ℝ) : Steer.Par := (0, knobs q.1 e q.2, l)
def panel : Set (ℝ × ℝ × ℝ) := Icc (-(1/2)) (1/2) ×ˢ Tuning.box

lemma continuous_dial (e l : ℝ) : Continuous (dial e l) := by
  refine continuous_const.prodMk ((continuous_pi fun j => ?_).prodMk continuous_const)
  fin_cases j
  · exact continuous_fst
  · exact continuous_const
  · exact continuous_snd.snd
  · exact continuous_snd.fst

lemma compact_panel : IsCompact panel :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

end Encore

open Encore in
def Instrument.Rich (i : Instrument) (J : ℕ) : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (m : Melody) (l d e : ℝ),
    m.Available i k J 0 l → |d| ≤ 1/2 → |e| ≤ 1 →
    ∀ K, dial e l '' panel ⊆ K →
      HasTwin m.seed (dial e l (d, 0, 0)) K

structure Instrument.Valid (i : Instrument) (creased : Bool) (J : ℕ) : Prop where
  hall : i.hall.Valid
  schedules {d} : |d| < 0.1 → ∀ g U, Tuning.Controls i.τ J (i.model d) i.C g U →
    ∃ f, Tuning.Schedule 0.5 i.hall.δ creased J g f
  rich : creased = true → i.Rich J

class MelodyAPI : Prop where
  prepare (creased : Bool) (k J : ℕ) (h : 24 ≤ J) (h' : J + 5 ≤ k) :
    ∃ i : Instrument, ∃ m : Melody, i.Valid creased J ∧ m.Valid i k J

end

/-! ### Scheduling -/

namespace Melody

open Tempo Encore

variable (i : Instrument) (m : Melody) (t : Schedule) (f : ℝ × ℝ → ℝ × ℝ)

/-- The tuning problem, now with the amplitude schedule fixed. -/
def chamber (a : ℝ) (p : ℝ × ℝ) := ge (m.g (t.setting a p))

def cycles : Cycles where
  K := range (Function.uncurry (t.input f)) ∪ dial t.e (t.l 0) '' panel
  hall := i.hall
  seed := m.seed
  setting := t.input f
  band := t.band m.κ0 m.cost
  sheet r u := m.sheet (t.input f r u)

structure Permitted (k J a S : ℕ) (A : ℝ → ℝ) : Prop where
  meet : t.Meets m.κ0 m.cost A a S
  allPages (b) : m.Available i k J b (t.l b)
  large : 24 ≤ J
  budget : J + 5 ≤ k
  years : 100 ≤ S
  small : Frame.common a ≤ 0.0001
  age : ((J + 3 : ℕ) : ℝ) * Frame.common a ≤ 0.01

variable {i m t f} {k J a S : ℕ} {A : ℝ → ℝ} {b : Bool}

lemma Valid.permitted (h : m.Valid i k J) (hl : 24 ≤ J) (hb : J + 5 ≤ k) :
    ∀ᶠ a in atTop, ∀ᶠ S in atTop, ∃ t A, Permitted i m t k J a S A := by
  obtain ⟨A, cA, pA, hA⟩ := small_width h.ample
  have hlim : Tendsto Frame.common atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim' := hlim.const_mul ((J + 3 : ℕ) : ℝ)
  rw [mul_zero] at hlim'
  filter_upwards [schedule h.rate h.pos h.tiny h.cost cA pA,
    hlim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 0.0001)),
    hlim'.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 0.01))]
    with a ha hs hg
  filter_upwards [ha, eventually_ge_atTop 100] with S ht hy
  obtain ⟨t, ht⟩ := ht
  refine ⟨t, A, ht, fun b => ?_, hl, hb, hy, hs, hg⟩
  exact hA b _ (Ioo_subset_Ioc_self (ht.l_mem b))

namespace Permitted

variable (h : Permitted i m t k J a S A)
include h

lemma free (y) : m.Performs i k J y (t.l y) t.d t.e :=
  h.allPages y _ _ (h.meet.d_small.le.trans (by norm_num)) (h.meet.e_small.le.trans (by norm_num))

lemma plays (y : ℝ) {p} (hp : p ∈ Tuning.box) :
    m.Plays i.hall k J (t.setting y p) := (h.free y).plays p hp

lemma equipped (y : ℝ) {p} (hp : p ∈ Tuning.box) :
    Equipped (m.g (t.setting y p)) :=
  let hy := h.plays y hp
  .of_cd ((by omega : 3 ≤ J + 5).trans h.budget) hy.tuned.gentle.base hy.smooth.fst.isCd

lemma controls : Tuning.Controls i.τ J (i.model t.d) i.C (m.chamber t) areaE where
  fits y := (h.free y).fits
  op := open_areaE
  sub := sub_areaE
  steady y _ hp := steady_back .e (h.plays y hp).smooth.fst.css
  setup y _ hp := (h.equipped y hp).e
  shoulder y _ hp := (h.plays y hp).shoulder
  sliced y _ hp := (h.equipped y hp).sliced_e
  cont y p hp :=
    (h.plays y hp).smooth.continuous_e h.budget
      ((h.meet.continuous_setting.tendsto (y, p)).mono_left nhdsWithin_le_nhds)

variable (hf : Tuning.Schedule 0.5 i.hall.δ b J (m.chamber t) f)
include hf

lemma plays_input (r u) : m.Plays i.hall k J (t.input f r u) :=
  h.plays _ (hf.mem ..)

section Crossing

variable {r : ℝ} (hr : r ∈ Icc (-1) 1)
include hr

lemma marked (u) :
    Marked i.hall m.sheet (t.input f r u) (m.g (t.input f r u))
      (m.rate (t.input f r u)) := by
  refine (h.plays_input hf r u).marked ?_ ?_
  · rw [t.input_cross f hr]
    exact hf.late _ _ (le_trans (by norm_num) hr.1)
  · rw [t.input_cross f hr]
    exact (hf.small ..).le

lemma stave :
    Cadence.Stave J a S (fun u => m.g (t.input f r u)) (fun u => m.sheet (t.input f r u))
      (t.band m.κ0 m.cost) where
  order := (by decide : 2 ≤ 24).trans h.large
  years := h.years
  small := h.small
  age := h.age
  cycle := h.meet.cycle
  base u := (h.equipped _ (hf.mem ..)).base
  cd u := (h.equipped _ (hf.mem ..)).cd
  held u := (h.marked hf hr u).held
  star u := by
    have hs := (h.marked hf hr u).star
    rw [t.input_cross f hr] at hs ⊢
    exact hs
  cont u := by
    have hc : Continuous (t.input f r) :=
      (h.meet.input_continuous hf.cont).comp (continuous_const.prodMk continuous_id)
    exact fun z hz => ((h.marked hf hr u).cont z hz).reindex (hc.tendsto u)
  per u := congrArg m.sheet (h.meet.input_periodic f r u)

end Crossing

lemma valid [Sheet.PoleAPI] (hi : i.Valid b J) :
    (m.cycles i t f).Valid b k J a S where
  large := h.large
  budget := h.budget
  hall := hi.hall
  continuous := h.meet.input_continuous hf.cont
  compact := (h.meet.input_compact hf.cont).union
    (compact_panel.image (continuous_dial _ _))
  even := h.meet.input_even f
  periodic := h.meet.input_periodic f
  const u := (t.input_anchor f (hf.anchor 0) u).trans (t.input_anchor f (hf.anchor 0) 0).symm

  mem r u := Or.inl ⟨(r, u), rfl⟩
  fine x hx := by
    have p : m.Plays i.hall k J x := by
      rcases hx with ⟨⟨r, u⟩, rfl⟩ | ⟨q, ⟨hd, hp⟩, rfl⟩
      · exact h.plays_input hf r u
      · exact (h.allPages 0 _ _ (abs_le.mpr hd)
          (h.meet.e_small.le.trans (by norm_num))).plays _ hp
    exact ⟨p.smooth, ⟨_, p.tuned⟩, p.flash, p.room⟩
  twin hb := by
    change HasTwin m.seed (t.input f (-4) 0) _
    rw [t.input_anchor f (hf.anchor 0)]
    exact hi.rich hb _ ((by omega : 3 ≤ J + 5).trans h.budget) m _ _ _ (h.allPages 0)
      (h.meet.d_small.le.trans (by norm_num)) (h.meet.e_small.le.trans (by norm_num))
      _ subset_union_right

  anchor := by
    refine (h.plays_input hf (-4) 0).anchor ?_ ?_
    all_goals rw [t.input_anchor f (hf.anchor 0)]; rfl

  course {r} hr u := by
    change Tuning.Course _ _ _ _ _ _ (ge (m.g (t.input f r u)))
    rw [t.input_of_mem f hr]
    exact hf.course _ _ hr

  stave hr := h.stave hf hr
  openings hr u := (h.marked hf hr u).openings _ ((h.stave hf hr).arena u).gentle
  rates {r} hr u := by
    change Tuneful _ _ (m.seed (t.input f r u))
    have he := (h.plays_input hf r u).tuned
    rw [t.input_cross f hr] at he ⊢
    exact he

end Permitted
end Melody

public theorem makeCyclesAPI [MelodyAPI] [Sheet.PoleAPI] : CyclesAPI where
  exists_cycles b k J hl hb := by
    obtain ⟨i, m, hi, hm⟩ := MelodyAPI.prepare b k J hl hb
    refine (hm.permitted hl hb).mono fun a ha => ha.mono fun S hs => ?_
    obtain ⟨t, A, ht⟩ := hs
    obtain ⟨f, hf⟩ := hi.schedules ht.meet.d_small _ _ ht.controls
    exact ⟨_, ht.valid hf hi⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.makeCyclesAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

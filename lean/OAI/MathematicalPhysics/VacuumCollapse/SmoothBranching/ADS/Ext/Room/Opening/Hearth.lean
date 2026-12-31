module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.OpeningPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Aisle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Preview
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn.EllWeylRawLit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Opening.Kindle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Banding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomCarapace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Facts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew.Keeper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Crew.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStageContracts

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# From sweep to exterior solution

ADS rattach. Geometry of the band for opening the exterior; clearance to
realize sources behind the screen. Assembly of surgery (see
`Instructions.ignite`) and continuation:

* `Edit`: target for the negative sweep. In particular, through
  the region reaching up to a little past the screen, an
  edit so Einstein density and change of gauge are very small.
* `Edit.instructions`: this is enough to license the surgery
  with the mask from the band geometry.
* `Torch`: also after *real* correction and reconstruction.
* `Torch.pilot`: get the exterior metric with its comparison
  properties, e.g. for the subsequent wave operations. This
  includes the raw sources needed for further continuation to
  the flat end.

Second part: doing the negative sweep, getting the `Edit`,
and concluding.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Opening

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix D.Geo.Shore KArith
section

open Ultra ZoomCalc Ell AxK EE.Spot
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Station Silo Zones

theorem widen [Zoom] {w v h a Λ S H} (l : Light w h a Λ S H) (wv : w ≤ v) :
    Light v h a Λ S H :=
  ⟨⟨l.pos, l.high, l.width.mono wv, l.spin⟩,
    ⟨l.sourceS.toKSymM, l.sourceS.lifts,
      fun x => (l.sourceS.hol x).mono (disc_anti wv), l.sourceS.support⟩,
    ⟨l.sourceH.toKSymV, l.sourceH.lifts,
      fun x => (l.sourceH.hol x).mono (disc_anti wv), l.sourceH.support⟩,
    l.cosmo, l.highS, l.highH⟩

variable [Request] [Design] [Forecast] [Block]

omit [Forecast] in
theorem spin_high : High 0 Harbor.spinRef := by
  unfold Harbor.spinRef
  zprice []

omit [Forecast] in
theorem kerr_ward [KerrK.Theory] [Cal.ZoomTheory] : Solver.Ward 0 Harbor.kerr :=
  Solver.Ward.bl spin_high

/-- Pilot comparison prices: close to underlying preview on the whole belt
of the solved domain, and still closer to the preliminary solution on
certain strips. -/
def toll : ℝ := openingYear.f * openingYear.menu.v 234.21

def target : ℝ := 10^6 * openingYear.farPay

/-- Width for the sweep and the last stationary correction. -/
def work : ℝ := openingYear.x * c 73

structure Purses : Prop where
  wide : opening.width opening.N ≤ work
  clearance : clearanceFee ≤ work
  large : (s 799 : ℝ) ≤ work
  slack : 10^12 * work ≤ toll
  seed : 101 * toll ≤ opening.start - opening.gain
  comparison : toll ≤ target
  goal : 101 * target ≤ opening.goal

theorem purses [Forecast.Ready] : Purses := by
  constructor
  · change opening.width opening.N ≤ openingYear.x * c 73
    rw [Dial.width]
    dsimp [Dial.N, Dial.fee, opening, Dial.dawn]
    eprice [openingYear.pos]
  · dsimp [clearanceFee, work, openingYear, Stage.Lane.startWt]; eprice []
  · dsimp [work, openingYear, Stage.Lane.startWt]; eprice []
  · unfold work toll
    eprice [openingYear.pos]
  · dsimp [toll, opening, Dial.dawn, Dial.gain]
    eprice [openingYear.pos]
  · unfold toll target
    eprice [openingYear.pos]
  · dsimp [opening, Dial.dawn, target]
    eprice [openingYear.pos]

def scale : Radial.Scale :=
  ⟨work, Band.fee, 100*toll, 100*target, 0⟩

def steps : ℕ := ⌈100*target / Band.fee⌉₊

def level (i : ℕ) : ℝ := min 1 (i / (steps + 1 : ℝ))

theorem level_mem (i : ℕ) : level i ∈ Set.Icc 0 1 :=
  ⟨le_min (by norm_num) (by positivity), min_le_left ..⟩

theorem level_next {i : ℕ} (hi : i < steps) : level i < level (i+1) := by
  have p : 0 < (steps : ℝ) + 1 := by positivity
  change level i < min 1 _
  refine lt_min (lt_of_le_of_lt (min_le_right ..) ?_) (lt_of_le_of_lt (min_le_right ..) ?_)
  · exact (div_lt_one p).mpr (by exact_mod_cast hi.trans (Nat.lt_succ_self _))
  · exact (div_lt_div_iff_of_pos_right p).mpr (by exact_mod_cast Nat.lt_succ_self _)

section
variable [Forecast.Ready]

theorem band_cost : Band.cost ≤ work :=
  le_trans (by eprice []) purses.large

theorem work_pos : 0 < work := lt_of_lt_of_le (by eprice []) purses.large

theorem width_le : work ≤ toll / 10 := by karith [purses.slack, work_pos]

theorem work_le : work ≤ toll := by karith [purses.slack, work_pos]

theorem toll_pos : 0 < toll := work_pos.trans_le work_le

theorem target_pos : 0 < target := toll_pos.trans_le purses.comparison

theorem clearance_cost : 10^12 * clearanceFee ≤ toll := by
  karith [purses.clearance, purses.slack]

theorem scale_good : scale.Good steps := by
  have p : 0 < Band.fee := by eprice []
  refine ⟨work_pos.le, p, ?_, ?_, ?_, Price.zero⟩
  · have e : Band.fee ≤ Band.cost := by eprice []
    dsimp only [scale]
    karith [e, band_cost, purses.slack, work_pos]
  · dsimp only [scale]
    karith [purses.comparison]
  · have e : 100*target ≤ steps * Band.fee := (div_le_iff₀ p).mp (Nat.le_ceil _)
    dsimp only [scale]
    karith [e, toll_pos]

end

/-! ## Opening band geometry -/

open Relay
open Radial (Point)

def edge := shell 0.34

omit [Forecast] in
theorem shell_mono {a b : K} (h : a ≤ b) : shell a ⊆ shell b :=
  fun _ hp => le_trans hp h

omit [Forecast] in
theorem shell_iff {a : K} {x} : x ∈ shell a ↔ |srad x - 3| ≤ a := Iff.rfl

variable [Beacon] [Grain]
variable {x y : Point} {t : ℝ}

open Zones.Band (σ B sigPos bPos)

theorem height_size (hx : 0 < srad x) :
    bandOf.height (sdir x) ∈ Set.Icc (0.06*σ) (0.24*σ) := by
  obtain ⟨l, h⟩ := Beacon.good.size _ (dir_dot hx)
  exact ⟨l, h.trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (mul_nonneg (by norm_num) (mon_pos _).le)) sigPos.le)⟩

theorem near (hx : 0 < srad x) (hz : -8*B ≤ bandOf.z x) :
    3 + 0.05 * σ ≤ srad x := by
  have e : -0.01 ≤ bandOf.z x := (le_trans (by zprice +sign []) hz)
  kshore [(height_size hx).1, (le_div_iff₀ sigPos).mp e]

theorem layer_near (ht : 0 ≤ t) (hx : x ∈ bandOf.layer t) :
    3 + 0.05 * σ ≤ srad x :=
  near (by kshore [hx.1.belt])
    ((le_div_iff₀ bPos).mp (Band.tight_layer ht hx).1)

theorem layer_cold [BandTheory] {X : Pin} (ht : t ∈ Set.Icc 0 1)
    (hx : X.2 ∈ bandOf.layer t) (hc : X ∈ bandOf.cold t) :
    0.9 * bandOf.rho X.2 ≤ bandOf.z X.2 := by
  have o := (BandTheory.valid bandOf_ok t ht).outer X ⟨hx, hc⟩
  apply (le_div_iff₀ (bandOf.rho_pos _)).mp
  kshore [o.lap, ht.1]

theorem layer_split [BandTheory] {X : Pin} (ht : t ∈ Set.Icc 0 1)
    (hz : -2*B ≤ bandOf.z X.2) :
    X.2 ∈ bandOf.layer t ∨ X ∈ bandOf.cold t := by
  by_cases hx : Band.shell X.2
  · apply (BandTheory.valid bandOf_ok t ht).split X hx
    rw [capped.lap_iff]
    kshore [(le_div_iff₀ bPos).mpr hz]
  · exact .inr (.inl hx)

theorem beyond (hx : 0 < srad x) (hz : bandOf.z x ≤ 1) :
    srad x ≤ 3.01 := by
  have a := (div_le_iff₀ sigPos).mp hz
  have b : σ ≤ 0.005 := by zprice +sign []
  kshore [a, b, (height_size hx).2]

theorem mask_cold {X : Pin} (ht : 0 ≤ t) (hx : 0 < srad X.2)
    (hz : -2*B ≤ bandOf.z X.2) (hc : X ∈ bandOf.cold t) :
    0.9 * bandOf.rho X.2 ≤ bandOf.z X.2 := by
  rcases hc with hole | low | high
  · by_contra! h
    have far := beyond hx (by kshore [h, (bandOf.rho_mem X.2).2])
    have near := near hx (by kshore [hz, bPos])
    exact hole (by unfold Band.shell; kshore [near, far, sigPos])
  · exfalso; kshore [low.lap, (le_div_iff₀ bPos).mpr hz]
  · apply (le_div_iff₀ (bandOf.rho_pos _)).mp
    kshore [high.lap, ht]

/-! ## Continuation outside the footprint -/

def foot : Set Point :=
  {x | 2.66 ≤ srad x ∧ bandOf.z x ≤ -1.5*B}

def envelope : Set Point :=
  {x | 2.63 ≤ srad x ∧ bandOf.z x ≤ -B}

theorem envelope_bound (hx : x ∈ envelope) : srad x ≤ 3.01 :=
  beyond (by kshore [hx.1]) (by kshore [hx.2, bPos])

theorem mask [Forecast.Ready] [BandTheory] : Mask work bandOf.cut :=
  let c := BandTheory.cut bandOf_ok
  ⟨c.broad.lifts, fun x => (c.broad.hol x).mono (disc_anti band_cost), c.price,
    fun t x => c.stationary x t, c.rot, c.rev⟩

theorem covers [BandTheory] (x) (hx : x ∈ edge) (n : x ∉ foot) :
    bandOf.cut x = 1 := by
  have e := shell_iff.mp hx
  apply (BandTheory.cut bandOf_ok).one _ (by kshore [e]) (by kshore [e])
  exact le_of_not_gt fun h => n ⟨by kshore [e], h.le⟩

omit [Forecast] [Grain] in
theorem tiny_height (h : T.Bridge.Tiny .base x) :
    |srad x - 3| ≤ 0.01*σ := by
  have e := h.1
  change |srad x - (3 + σ * K.real ridgeR)| ≤ σ * mon (s 299) at e
  norm_num [ridgeR] at e
  have q : mon (s 299) ≤ 0.001 := by zprice +sign []
  kshore [e, sigPos, mul_le_mul_of_nonneg_left q sigPos.le]

theorem tiny_foot (h : T.Bridge.Tiny .base x) : x ∈ foot := by
  have d := tiny_height h
  have s' : σ ≤ 1 := by zprice +sign []
  have p : 0 < srad x := by kshore [d, s']
  refine ⟨by kshore [d, s'], le_trans (b := -0.01) ?_ (by zprice +sign [])⟩
  apply (div_le_iff₀ sigPos).mpr
  kshore [d, sigPos, (height_size p).1]

omit [Forecast] [Grain] in
theorem width_nonneg : 0 ≤ Harbor.width := by
  unfold Harbor.width; price []

section
variable [AxK.Theory] [ArcTheory]

theorem near_z (hx : ExactPrice 0 (srad x)) (hy : High Harbor.width (y-x)) :
    |bandOf.z y - bandOf.z x| ≤ 0.01*B := by
  have a := ray_high hx.low width_nonneg hy
  have r := rad_high hy
  unfold Harbor.width at a r
  have d : High (s 271) ((srad y - srad x)/σ) := by zprice [r]
  have z := Band.Drift.z_fine bandOf_ok hx (a.mono (by price [])) d (by price [])
  zprice +sign [z, bPos]

end

structure Carapace (W : Hy (Set (V 4))) : Prop where
  basin : Ev (Ell.Basin h Station.clearance W (Canals.terminus W))
  inside : ∀ x ∈ foot, disc Harbor.width x ⊆ Canals.kernel W
  bounded : Canals.hull W ⊆ envelope

theorem skirt_iff (l a : ℝ) :
    x ∈ Canals.skirt Beacon.height l a ↔
      K.real l ≤ srad x ∧ bandOf.z x ≤ K.real a * B := by
  refine and_congr Iff.rfl ((?_ : _ ↔ _).trans (div_le_iff₀ sigPos).symm)
  change srad x ≤ 3 + bandOf.height (sdir x) + K.real a * σ * B ↔ _
  rw [mul_right_comm (K.real a) σ]
  constructor <;> intro e <;> kshore [e]

theorem carapace [AxK.Theory] [ArcTheory] [Canals.CarapaceTheory] :
    ∃ W, Carapace W := by
  obtain ⟨W, b, i, o⟩ := Canals.carapace
    (l₁ := 2.63) (l₂ := 2.65) (a₁ := -1.2) (a₂ := -1)
    Beacon.good (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨W, b, ?_, ?_⟩
  · intro x hx y hy
    have e := beyond (x := x) (by kshore [hx.1]) (by kshore [hx.2, bPos])
    have z := near_z (round_bounds (by kshore [hx.1]) (by kshore [e])) hy
    have r := (rad_high hy).mono width_nonneg
    have a : |srad y - srad x| ≤ 0.005 := by zprice +sign [r]
    apply i
    rw [skirt_iff]
    kshore [hx.1, hx.2, bPos, z, a]
  · intro x hx
    have e := (skirt_iff ..).mp (o hx)
    exact ⟨by kshore [e], by kshore [e]⟩

namespace Carapace

variable {W : Hy (Set (V 4))}

theorem clear (c : Carapace W) : Ell.Clear foot W := by
  refine ⟨Harbor.width, fun x hx => Set.disjoint_left.mpr fun _ hxy hy => ?_⟩
  have v := c.inside _ hy (high_rev hxy)
  obtain ⟨_, r, f⟩ := hx
  exact ev_not.mp f (v r)

end Carapace

/-- Outer through radius 4.5 implies this coarser cover. -/
structure Past (x : Point) : Prop where
  pos : 0 < srad x
  bottom : -0.2 * B ≤ bandOf.z x
  top : srad x ≤ 4.8

theorem field_outer [Harbor.Morn] (h : Harbor.Morn.height = Beacon.height)
    (hx : x ∈ Harbor.outer 4.5) : Past x := by
  refine ⟨hx.2.1, ?_, ?_⟩
  · have b := hx.2.2
    rw [show Harbor.Morn.height = bandOf.height from h] at b
    rcases b with e|e
    · have a : 0 ≤ bandOf.z x := div_nonneg (by kshore [e]) sigPos.le
      kshore [a, bPos]
    · unfold Harbor.width at e
      unfold Band.z
      zprice +sign [e, bPos]
  · rcases hx.1 with e|e
    · kshore [e]
    · have r := e.mono width_nonneg
      have a : |srad x - 4.5| ≤ 0.1 := by zprice +sign [r]
      kshore [a]

namespace Past

theorem lower (e : Past x) : 3 + 0.05*σ ≤ srad x :=
  near e.pos (by kshore [e.bottom, bPos])

theorem mem (e : Past x) : x ∈ kBelt := .inl
  ⟨by kshore [e.lower, sigPos], by kshore [e.top]⟩

theorem exact_radius (e : Past x) : ExactPrice 0 (srad x) := by
  have a : 3 ≤ srad x := by kshore [e.lower, sigPos]
  zprice +sign [a, e.top]

theorem cell [AxK.Theory] [ArcTheory] {W : Hy (Set (V 4))} (e : Past x) (c : Carapace W) (g : K) :
    Cell g W Harbor.width x := by
  refine ⟨width_nonneg, e.mem, .inr (.inl ?_), ?_⟩
  · unfold Harbor.width
    have a : 0.05 * σ ≤ srad x - 3 := by kshore [e.lower]
    zprice +sign [a, sigPos]
  · intro y hy yW
    kshore [near_z e.exact_radius hy, (c.bounded yW).2, e.bottom, bPos]

end Past

theorem far_cell [AxK.Theory] {W : Hy (Set (V 4))} (c : Carapace W)
    (hx : srad x ∈ Set.Icc 3.1 4.7) (g : K) : Cell g W 0 x := by
  refine ⟨le_rfl, .inl ⟨by kshore [hx.1], by kshore [hx.2]⟩, .inr (.inl ?_), ?_⟩
  · have a : 0.1 ≤ srad x - 3 := by kshore [hx.1]
    zprice +sign [a]
  · intro y hy yW
    have a : |srad y - srad x| ≤ 0.01 := by zprice +sign [rad_high hy]
    kshore [a, hx.1, envelope_bound (c.bounded yW)]

/-! ## Reserves in the carapace -/

open T.Bridge

variable [Backdrop] [Vista]

section
omit [Beacon] [Grain]

omit [Forecast] [Vista] [Backdrop] in
theorem spin_reads : Reads Harbor.spinRef holeSpin :=
  (((Reads.ofNat 3).sqrt).mul T.sZ_reads).div (.ofNat 2) two_ne_zero

theorem h_eq : dawnGroundK.h = T.hZ :=
  T.hZ_reads.of_eq

theorem spin_eq : dawnGroundK.a = Harbor.spinRef :=
  spin_reads.of_eq

theorem ground_h_reads : Reads dawnGroundK.h h := h_eq.symm ▸ T.hZ_reads

theorem ground_spin_reads : Reads dawnGroundK.a holeSpin := spin_eq.symm ▸ spin_reads

structure SmallGround : Prop where
  source {x : Point} : x ∈ Canals.hull (Function.support dawnGround.S) → Tiny .base x
  gauge {x : Point} : x ∈ Canals.hull (Function.support dawnGround.H) → Tiny .base x
  disk {x : Point} : x ∈ Canals.hull (Function.support dawnGround.SD) →
    ∀ y ∈ Canals.stack x, Tiny .base y
  region : Ev (Region (Function.support dawnGround.SD))

theorem smallGround [T.Ridge] [T.Glide.Loop] [T.Glide.Early] [Dawn] :
    SmallGround where
  source h := (Dawn.sector.source h).1
  gauge h := (Dawn.sector.gauge h).1
  disk h y hy := (Dawn.sector.disk h y hy).1
  region := Dawn.sector.region

variable [Respond] [BackdropFit]

theorem matchesS [TransferTheory] : MatchesM dawnGroundK.S dawnGround.S :=
  ⟨BackdropFit.checked.mono fun b => b.allowed.sourceS,
    BackdropFit.isOpen.source.tame.models_shadowZ,
    BackdropFit.isOpen.source.tame⟩

theorem matchesH [TransferTheory] : MatchesV dawnGroundK.H dawnGround.H :=
  ⟨BackdropFit.checked.mono fun b => b.allowed.sourceH,
    BackdropFit.isOpen.gauge.tame.models_shadowZ,
    BackdropFit.isOpen.gauge.tame⟩

variable [TransferTheory]

theorem SmallGround.stress (g : SmallGround) (hx : dawnGroundK.S x ≠ 0) :
    Tiny .base x :=
  g.source ⟨_, .rep x, ev_not.mpr fun h0 =>
    hx ((matchesS.models trivial (.rep x)).eq .zero h0)⟩

theorem SmallGround.vec (g : SmallGround) (hx : dawnGroundK.H x ≠ 0) :
    Tiny .base x :=
  g.gauge ⟨_, .rep x, ev_not.mpr fun h0 =>
    hx ((matchesH.models trivial (.rep x)).eq .zero h0)⟩

end

theorem Carapace.stores [Respond] [BackdropFit] [Canals.Theory]
    {W : Hy (Set (V 4))} (c : Carapace W) (g : SmallGround) :
    Ev (Stores h holeSpin dawnGround.S dawnGround.H dawnGround.SD
      clearance W (Canals.terminus W)) := by
  have d : Ev (Function.support dawnGround.SD ⊆ Canals.terminus W) := by
    refine Canals.at_terminus g.region (c.basin.mono fun b => ⟨b.time, b.axial, b.rev⟩)
      fun x hx => ⟨?_, fun y hy => c.inside y (tiny_foot (g.disk hx y hy)) mem_disc_self⟩
    have a := (g.disk hx x ⟨rfl, le_rfl⟩).2
    exact lt_of_le_of_lt a (show T.hZ < _ by zprice +sign [])
  exact ((BackdropFit.checked.and c.basin).and d).mono fun ⟨⟨b, n⟩, e⟩ =>
    ⟨b.allowed, n, b.nominal, b.separate, e, b.small⟩

/-! ## Input from the negative sweep -/

open Filter

variable [DawnStock] [KRespond]

abbrev seed : KFieldM := dawnGroundK.kcr 0 dawnS

abbrev wave (f : KFieldM) := DeT.w f (KerrK.bl dawnGroundK.a)

def gap (k : KFieldM) := wave (seed + k) - wave seed

/-- Occasion for a comparison through this layer. -/
def Clean (x : Point) : Prop :=
  x ∈ bandOf.layer 0 → ∀ y ∈ bandOf.layer 0, bandOf.cone x y →
    Price opening.goal (dawnS y)

/-- The edit obtained by sweeping. -/
structure Edit (k : KFieldM) : Prop where
  source : KSourceM work k
  outside : ∀ x, x ∉ edge → k =ᶠ[nhdsZ x] 0
  price : Price (100*toll) k
  swept : ∀ x ∈ edge, -2*B ≤ bandOf.z x →
    Price (100*target) (ein (dawnMist + k) x) ∧
    Price (100*target) (wave (dawnMist + k) x - wave dawnMist x)
  compare : ∀ x, Past x → Clean x → Price target (k x)

/-! ## From sweep to exterior -/

section
omit [Beacon] [Grain]
variable [AxK.Theory]

theorem seed_local [DawnHouse] (hx : x ∈ edge) : seed =ᶠ[nhdsZ x] dawnMist := by
  refine mem_nhdsZ.mpr ⟨0, ?_⟩
  intro y hy
  have p : |srad y - srad x| ≤ 0.01 := by zprice +sign [rad_high hy]
  have a : y ∈ shell 0.36 := shell_iff.mpr (by kshore [p, shell_iff.mp hx])
  exact (DawnHouse.agree a).symm

theorem seed_div [DawnHouse] :
    divDen seed dawnS = divDen dawnMist dawnS := by
  funext x
  unfold divDen
  by_cases h : dawnS x = 0
  · rw [h]
    funext i
    simp [EE.divDen]
  · rw [christ_congr (seed_local (DawnHouse.support h))]

end

/-- Sweep and surgery, including the comparison estimates. -/
structure Torch [Respond] [Threshold] (k : KFieldM) (W : Hy (Set (V 4)))
    (S : Hy FieldM) (H : Hy FieldV) : Prop
    extends Edit k, Carapace W,
      Burning toll target dawnGroundK.h h holeSpin preview (seed + k) W S H

section
variable [AxK.Theory] [Forecast.Ready]

variable {k : KFieldM}
  [BandTheory] [Respond] [BackdropFit] [DawnHouse] [DawnProgram] [DawnShow]
  [Cal.ZoomTheory] [ArcTheory] [GaugeTheory] [TransferTheory] [FilterTheory]
  [LightTheory] [KerrK.Theory]

theorem Edit.instructions (e : Edit k) (g : SmallGround) :
    Instructions work toll target dawnGroundK.h dawnGroundK.a dawnS dawnGroundK.H
      k (gap k) bandOf.cut edge foot := by
  have l := widen DawnHouse.light purses.wide
  obtain ⟨v, p⟩ := Solver.wGap l (by karith [toll_pos]) e.source e.price
  refine ⟨toll_pos, width_le, purses.comparison, l, DawnHouse.support,
    fun _ h => tiny_foot (g.vec h), ?_, e.source, v, fun _ _ => rfl,
    e.outside, fun x _ => e.price x,
    fun x _ => (p x).mono (by karith [work_le, toll_pos]), mask, covers, ?_⟩
  · refine KY.of_price l.pos l.high.price fun x _ => ?_
    change Price _ (divDen seed dawnS x)
    rw [seed_div]
    exact (DawnShow.session.div x).mono (by karith [purses.goal, target_pos])
  · intro x _ hx m
    have a := seed_local hx
    have b : seed + k =ᶠ[nhdsZ x] dawnMist + k := a.add (EventuallyEq.refl ..)
    change Price _ (ein (seed + k) x) ∧
      Price _ (wave (seed + k) x - wave seed x)
    rw [ein_congr b]
    unfold wave
    rw [w_congr b, w_congr a]
    exact e.swept x hx ((BandTheory.cut bandOf_ok).support x m).2.2

theorem Edit.torch [Preview] [Threshold] [Canals.Theory] [Canals.CarapaceTheory]
    [SealTheory] [LightToolsTheory] [BoxTheory] [Fuse.Theory] [EE.Theory] [ElemTheory]
    (e : Edit k) (g : SmallGround) : ∃ W S H, Torch k W S H := by
  obtain ⟨W, c⟩ := carapace
  have early := widen Preview.light (le_trans (by price []) purses.large)
  have buy : KY dawnGroundK.h (90*toll) (dawnS - dawnGroundK.S) :=
    KY.of_price early.pos early.high.price fun x _ =>
      (DawnHouse.close x).mono (by karith [purses.seed, toll_pos])
  obtain ⟨S, H, b⟩ := (e.instructions g).ignite
    (W := W) (D := Canals.terminus W) (θ := clearance) (T := dawnGround.SD)
    (hr := h) (ar := holeSpin) early buy matchesS matchesH
    (Carapace.stores (W := W) c g) c.clear ground_h_reads ground_spin_reads
    ⟨_, T.mon_reads _, by zprice []⟩ clearance_cost
  exact ⟨W, S, H, e, c, b⟩

end

/-! ## Exterior readout -/

variable [Respond] [Threshold]

namespace Torch

variable {k : KFieldM} {W : Hy (Set (V 4))} {S : Hy FieldM} {H : Hy FieldV}
variable (b : Torch k W S H)
include b

local notation "L" => lit h holeSpin S H
local notation "R" => cr h holeSpin 0 S H

variable [AxK.Theory]

theorem farSource [Canals.ScreenTheory] : Ev (FarSource h holeSpin S H) := by
  have bound : Ev (W ⊆ {x | Ax.srad x < 3.45}) := by
    apply Canals.ev_subset (b.basin.mono fun u => u.toRegion)
    · exact Ev.of_forall fun t x hx => hx
    · intro z hz r hr
      exact (model_srad trivial hr).ev_lt (Reads.real 3.45)
        (by kshore [envelope_bound (b.bounded hz)])
  exact ((((b.safe.and b.conserved).and b.supportS).and b.supportH).and bound).mono
    fun ⟨⟨⟨⟨s, d⟩, m⟩, v⟩, u⟩ =>
      ⟨s, fun _ hx => ⟨of_not_not fun n => hx.not_gt (u (m n)),
        of_not_not fun n => hx.not_gt (u (v n))⟩, fun x _ => congrFun d x⟩

variable {p : ℝ}

omit [AxK.Theory] in
theorem close [Preview] [Forecast.Ready] (c : Cell dawnGroundK.h W p x) :
    Price (2*T.hVal) (L x - Harbor.kerr x) := by
  rw [← sub_add_sub_cancel _ (preview x)]
  exact ((b.base_close c).mono ((le_trans (by price []) purses.large).trans work_le)).add
    (Preview.close c.mem)

variable [Preview] [Forecast.Ready] [Cal.ZoomTheory] [KerrK.Theory] [ArcTheory]

omit [AxK.Theory] in
theorem ne (c : Cell dawnGroundK.h W p x) : (L x).det ≠ 0 :=
  ((kerr_ward.nd c.mem).move ((b.close c).high (by price []))).ne

variable [TransferTheory] [SealTheory]

theorem far (x) (hx : srad x ∈ Set.Icc 3.19 4.4) (j : ℕ)
    (v : Fin j → Point) (hv : Price 0 v) :
    Price (2*T.hVal) (iterZ j (L - Harbor.kerr) x v) := by
  have c y (hy : y ∈ disc 0 x) : Cell dawnGroundK.h W 0 y := by
    have a : |srad y - srad x| ≤ 0.01 := by zprice +sign [rad_high hy]
    exact far_cell b.toCarapace ⟨by kshore [a, hx.1], by kshore [a, hx.2]⟩ _
  have cx := c x mem_disc_self
  have l : Hol (L - Harbor.kerr) (disc 0 x) :=
    (b.toKindling.hol cx).sub (kerr_ward.hol cx.mem)
  simpa only [sub_self, mul_zero, add_zero] using
    l.price_iterZ_disc' (fun y hy => b.close (c y hy)) mem_disc_self j hv

theorem gauge [CRToolsTheory] (c : Cell dawnGroundK.h W p x) :
    DeT.w L Harbor.kerr x = 0 :=
  b.toKindling.gauge c spin_reads (by zprice +sign [spin_high]) (b.ne c)

open Harbor

theorem pilot [Canals.ScreenTheory] [CRToolsTheory] :
    ∃ _ : Morn, Morn.Ready ∧ Morn.Halo ∧ Morn.RawLit ∧ Pilot := by
  let : Morn := ⟨Beacon.heightR, Beacon.height, preview, L, toll⟩
  have car := b.toCarapace
  have lit := b.toKindling
  have c x (hx : x ∈ outer 4.5) : Cell dawnGroundK.h W width x :=
    (field_outer rfl hx).cell car dawnGroundK.h
  have models : ModelsOn L R (outer 4.5) :=
    fun x hx _ => (lit.draws (c x hx)).reads
  have large := purses.large.trans work_le
  refine ⟨inferInstance, ?_, ⟨Preview.halo⟩, ⟨S, H, b.farSource, models, ?_⟩, ?_⟩
  · exact
      { height_ok := Beacon.good
        early_ok := Preview.belt
        lit_ok := {
          symm := fun x hx => lit.symm (c x hx)
          toric := fun x hx => lit.toric (c x hx)
          rev := fun x hx => lit.reversible (c x hx)
          lifts := ⟨R, models⟩
          hol := fun x hx => lit.hol (c x hx)
          close := fun x hx => b.close (c x hx)
          vacuum := fun x hx => lit.vacuum (c x hx) (b.ne (c x hx)) }
        toll_large := le_trans (by price []) large
        opening := fun x hx => b.base_close (c x hx)
        far := fun x hx j _ => b.far x hx j }
  · intro x hx
    obtain ⟨_, n, _, t⟩ := lit.draws (c x hx)
    exact t n.mem
  · refine ⟨rfl, rfl, rfl, large, fun x hx =>
      Preview.venue (le_trans (shell_iff.mp hx) (by norm_num)),
      fun x hx => b.gauge (c x hx), ?_⟩
    intro x hx _ h
    change Price target (L x - seed x)
    have e : L x - seed x = (L x - (seed + k) x) + k x := by rw [Pi.add_apply]; abel
    rw [e]
    exact (b.high_close (c x hx)).add (b.compare x (field_outer rfl hx) h)

end Torch

end

/-!
# Final negative sweep and comparison

ADS `rattach`. After the earnings on the upper band from
the opening, sweep in bare vacuum to the screen.
This needs an accompanying comparison through a chamber.

Format:

* `Receipts`: data from the station needed for this sweep.
* `law`: all requirements of the sweep iteration.
* `edit`: edit to the station output with bounded radial support and
  the local comparisons through chambers.
-/

section

open Ultra ZoomCalc Ell AxK EE.Spot
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Relay Station Silo T.Bridge Crew
open Zones hiding radius ray Loc
open Radial hiding ein
open Zones.Band (σ B)

/-- Tame to the first two derivatives, with no cost at all. -/
structure Cheap [Zoom] (w : ℝ) (x : Point) (f : MetricSlice K) : Prop where
  tidy : Sweep.Tidy w x f
  dm : Price 0 (dm f x)
  ddm : Price 0 (ddm f x)

namespace Cheap

variable [Zoom] {w v : ℝ} {x : Point} {f g : MetricSlice K} {s : Strip}

theorem mono (a : Cheap w x f) (h : w ≤ v) : Cheap v x f :=
  ⟨a.tidy.mono h, a.dm, a.ddm⟩

theorem of_zero [Cal.ZoomTheory] [Pavilion] (h : Sweep.Tidy 0 x f) : Cheap 0 x f := by
  have d := h.self_derivatives le_rfl
  rw [neg_zero, mul_zero, neg_zero] at d
  exact ⟨h, d.1, d.2⟩

theorem of_close [Cal.ZoomTheory] [Pavilion]
    (a : Cheap w x f) (w0 : 0 ≤ w) (b : Sweep.Tidy w x g)
    (h : Raw.PriceOn (disc w x) (2*w) (g - f)) : Cheap w x g :=
  let d := b.derivatives a.tidy w0 h
  ⟨b, Sweep.by_gap a.dm (d.1.mono (by karith [w0])), Sweep.by_gap a.ddm
    (d.2.mono (by karith []))⟩

theorem mild (hs : s.Short) (a : ∀ y ∈ s.zone, Cheap w y f) :
    MildOn s.fee s.base s.zone f :=
  ⟨fun y hy => (a y hy).tidy.nice, fun y hy => (a y hy).tidy.pay.mono
      (neg_nonpos.mpr hs.fee.le), fun y hy => (a y hy).tidy.det.mono hs.fee.le,
    fun y hy => (a y hy).dm.mono (neg_nonpos.mpr hs.base),
    fun y hy => (a y hy).ddm.mono (by karith [hs.base])⟩

end Cheap

variable [Request] [Design] [Forecast] [Block] [Beacon] [Grain]
variable {x y : Point} {t : ℝ}

abbrev layer := bandOf.layer 0

theorem in_layer (ht : 0 ≤ t) (hx : x ∈ bandOf.layer t) : x ∈ layer :=
  show (0, x) ∈ bandOf.zone 0 from bandOf.zone_anti ht hx

theorem belt (hx : x ∈ layer) : x ∈ Sweep.belt := hx.1.belt

theorem edge_mem (hx : x ∈ layer) : x ∈ edge :=
  shell_mono (by norm_num : (0.2 : K) ≤ 0.34) hx.1

/-! ## Background -/

omit [Forecast] [Beacon] [Grain] in
theorem spin_bound : |Harbor.spinRef| ≤ 1/2 := by zprice +sign [spin_high]

theorem bg_tidy [AxK.Theory] [KerrK.Theory] (hx : x ∈ layer) :
    Sweep.Tidy 0 x Harbor.kerr :=
  Sweep.tidy_kerr spin_bound (belt hx)

section
variable [KerrK.Theory]

theorem bg_outer (hx : x ∈ layer) :
    (Harbor.spinRef, x) ∈ KerrK.outer :=
  Sweep.outer spin_bound (Sweep.belt_lower (belt hx))

theorem bg_lift (ht : 0 ≤ t) :
    LiftsOn (static Harbor.kerr) (bandOf.zone t) := by
  have h := KerrK.model_bl.lifts.comp (U := bandOf.zone t)
    ((LiftsOn.const Harbor.spinRef).pair LiftsOn.id.snd)
    (fun _ hx => bg_outer (in_layer ht hx))
  exact h

variable [AxK.Theory]

theorem bg_probe (ht : 0 ≤ t) :
    tracked (bandOf.probes t) (static Harbor.kerr) :=
  fun _ a => (bg_tidy (in_layer ht a.2.1)).1 a.1.snd
    fun _ h => (a.2.2 _ h).1.snd.mono (bandOf.rate_nonneg _)

theorem bg_turn {o : Turn} {X : Pin} (ho : o ∈ still)
    (hx : X.2 ∈ layer) (hy : (o.act X).2 ∈ layer) :
    Harbor.kerr (o.act X).2 = o.O * Harbor.kerr X.2 * o.Oᵀ := by
  have e : shiftT (-o.time X.1) (o.act X).2 = o.O *ᵥ X.2 := by
    rw [shiftT_eq_add_smul, dt_eq, ← Pi.single_smul, smul_eq_mul, mul_one,
      Pi.single_neg]
    exact add_neg_cancel_right ..
  refine ((KerrK.toric_bl (bg_outer hy)).time (-o.time X.1)).symm.trans ?_
  rw [e]
  rcases ho with id | rev | ⟨z, rot⟩
  · simp [id, Harbor.kerr]
  · rw [rev, revM_mulVec, transpose_revM]
    exact KerrK.rev_bl (bg_outer hx)
  · rw [rot, rotM_mulVec]
    exact (KerrK.toric_bl (bg_outer hx)).axial z

end

/-! ## Receipts -/

variable [Backdrop] [Vista] [DawnStock] [KRespond]

structure Upper [DawnProgram] : Prop where
  band : ∀ x ∈ edge, 0.9 * bandOf.rho x ≤ bandOf.z x →
    Price opening.goal (dawnS x)
  probe : bandOf.probes 0 ⊆ DawnProgram.prog.arena.probe opening.N

structure Receipts : Prop where
  band : ∀ x ∈ edge, 0.9 * bandOf.rho x ≤ bandOf.z x →
    Price opening.goal (dawnS x)
  warm : Warm work (bandOf.probes 0) dawnMist
  seed : ∀ x ∈ layer, Price (100*toll) (dawnS x)
  clear : ∀ x ∈ edge, Price opening.goal (ein dawnMist x - dawnS x)
  whole : ∀ x, Wholesome 1e-6 (dawnVenueK x)
  venue : ∀ x ∈ layer, Cheap work x dawnVenueK
  close : Price (100*toll) (dawnMist - dawnVenueK)

section
omit [DawnStock]

variable [AxK.Theory]

omit [Backdrop] [Vista] [KRespond] in
theorem radial_buffer (hx : x ∈ layer) (hy : y ∈ disc Harbor.width x) :
    y ∈ shell 0.45 ∧ y ∈ kBelt := by
  have r := (rad_high hy).mono width_nonneg
  have a : |srad y - srad x| ≤ 0.01 := by zprice +sign [r]
  have b := shell_iff.mp (edge_mem hx)
  exact ⟨shell_iff.mpr (by kshore [a,b]), .inl ⟨by kshore [a,b], by kshore [a,b]⟩⟩

variable [Forecast.Ready] [Respond] [BackdropFit] [Preview] [Cal.ZoomTheory]
  [KerrK.Theory] [Pavilion]

/-- Cheap low derivatives, even in the polar zones:
use the preview width, but also the comparison to Kerr to
gain twice the width. -/
theorem venue_cheap (hx : x ∈ layer) : Cheap work x dawnVenueK := by
  have wide : x ∈ Harbor.wide 4.5 :=
    ⟨.inl (by kshore [hx.1.belt]),
      .inl (by kshore [layer_near le_rfl hx, Band.sigPos])⟩
  have eq : Set.EqOn preview dawnVenueK (disc Harbor.width x) :=
    fun _ hy => Preview.venue (radial_buffer hx hy).1
  have a := BackdropFit.isOpen.warm
  refine Cheap.mono (w := Harbor.width) ?_
    (le_trans (by unfold Harbor.width; price []) purses.large)
  have bg := (Cheap.of_zero (bg_tidy hx)).mono width_nonneg
  refine bg.of_close width_nonneg
    ⟨(Preview.belt.hol x wide).congr eq, fun y _ => ⟨a.bound y, (a.det_price y).low⟩⟩ ?_
  intro y hy
  rw [Pi.sub_apply, ← eq hy]
  exact (Preview.close (radial_buffer hx hy).2).mono (by unfold Harbor.width; price [])

end

theorem Upper.receipts [AxK.Theory] [Forecast.Ready] [Respond] [BackdropFit]
    [Preview] [Cal.ZoomTheory] [KerrK.Theory] [Pavilion] [DawnHouse]
    [DawnProgram] [DawnShow] [TransferTheory]
    (u : Upper) (small : SmallGround) : Receipts := by
  have ses := DawnShow.session
  have p : 100*toll ≤ opening.start - opening.gain := by karith [purses.seed, toll_pos]
  refine ⟨u.band, ses.toWarm.mono purses.wide u.probe, ?_,
    fun _ hx => ses.ein_sub _ (shell_mono (by norm_num : (0.34:K) ≤ 0.36) hx),
    BackdropFit.isOpen.wholesome, fun _ hx => venue_cheap hx, ses.close.mono p⟩
  intro x hx
  have e : dawnGroundK.S x = 0 := by
    by_contra n
    kshore [tiny_height (small.stress n), layer_near le_rfl hx, Band.sigPos]
  have h := (DawnHouse.close x).mono p
  rwa [Pi.sub_apply, e, sub_zero] at h

/-! ## Sweep scheme -/

def scheme : Scheme where
  upper := true
  turns := steps
  pattern i := bandOf.pattern (level i) (level (i+1))
  background := static Harbor.kerr
  seed := static dawnMist
  residual _ := ein

def agenda : Agenda where
  scale := scale
  group := still
  stage i := bandOf.stage (level i)
  sleeves i := bandOf.sleeve (level i) (level (i+1)) work

abbrev ReadyAt := Ready scheme agenda

namespace Receipts

variable {i : ℕ} {g : Radial.Sheet}
variable (r : Receipts)
include r

theorem ready [KeeperTheory] (i : ℕ) : ReadyAt i scheme.seed := by
  have a := fit_static r.warm
  refine ⟨a.symm, invariant_static r.warm.toKSymM, a.width, fun b hb =>
    r.warm.watches b (bandOf.probes_anti (level_mem i).1 hb), ?_, ?_⟩
  · rw [sub_self]; exact fun _ => Price.zero
  · exact fun _ _ _ => ⟨0, fun _ _ => rfl⟩

theorem to_venue (h : ReadyAt i g) (X) : Price (100*toll) (g X - dawnVenueK X.2) := by
  rw [← sub_add_sub_cancel _ (dawnMist X.2)]
  exact Price.add (h.close X) (r.close X.2)

section
variable [Warden.LowTheory] [Forecast.Ready]

theorem wholesome (h : ReadyAt i g) (X) : Wholesome 1e-7 (g X) := by
  refine (r.whole X.2).stable (h.symm X) fun i j => ?_
  have a : High 0 (g X i j - dawnVenueK X.2 i j) :=
    (r.to_venue h X i j).high (by karith [toll_pos])
  zprice +sign [a]

theorem fit (h : ReadyAt i g) : Fit work g :=
  let p x := r.wholesome h x
  ⟨h.broad, h.symm, fun x => Sweep.whole_pay (p x),
    fun x => lt_of_le_of_lt (p x).det (by norm_num),
    fun x => ⟨by simpa only [mul_zero] using (Sweep.whole_pay (p x)).detZ, Sweep.whole_det (p x)⟩⟩

theorem normal [AxK.Theory] (h : ReadyAt i g) (v) (hx : x ∈ layer) :
    Low 0 (Strip.sq (g (v,x)) (ray x)) :=
  Sweep.normal_low (belt hx) (r.wholesome h _) (by intros; norm_num)

theorem tidy (h : ReadyAt i g) (v x) : Sweep.Tidy work x (slice g v) :=
  Sweep.tidy_of_whole (Sweep.slice_uniform h.broad v) (fun _ => r.wholesome h _) x

theorem divergence [Cal.ZoomTheory] [EE.Theory] (h : ReadyAt i g) (v x) :
    divDen (slice g v) (slice (scheme.error g) v) x = 0 :=
  let t := r.tidy h v x
  let m : IsMetricAt (slice g v) x :=
    ⟨t.nice, Filter.Eventually.of_forall (fun _ => h.symm _), t.det.ne_zero⟩
  m.divDen_density 0 m.isVolumeAt

theorem cheap [Cal.ZoomTheory] [Pavilion] (h : ReadyAt i g) (v) (hx : x ∈ layer) :
    Cheap work x (slice g v) :=
  (r.venue x hx).of_close work_pos.le (r.tidy h v x) fun y _ =>
    (r.to_venue h (v,y)).mono (by karith [work_le, toll_pos])

end

section
omit r [Backdrop] [Vista] [DawnStock] [KRespond]

theorem tame {w : ℝ} (h : ∀ v x, x ∈ layer → Cheap w x (slice g v)) (i) :
    TameHot (agenda.sleeves i) g := by
  have hot (X : Pin) (hx : X ∈ (agenda.sleeves i).hot) :=
    h X.1 X.2 (in_layer (level_mem i).1 hx)
  have zone (v s) (hs : s ∈ (agenda.sleeves i).strips v) :
      0 ≤ s.base ∧ s.zone ⊆ layer := by
    obtain ⟨x, _, rfl⟩ := hs
    exact ⟨bandOf.rate_nonneg _, fun _ hy => in_layer (level_mem _).1 hy.1⟩
  exact ⟨fun X hx => (hot X hx).tidy.pay, fun X hx => (hot X hx).tidy.det,
    fun v s hs y hy => (h v y ((zone v s hs).2 hy)).dm.mono
      (neg_nonpos.mpr (zone v s hs).1),
    fun v s hs y hy => (h v y ((zone v s hs).2 hy)).ddm.mono
      (by karith [(zone v s hs).1])⟩

end

theorem seed_price {p} (hx : x ∈ edge) (hp : p ≤ opening.goal)
    (h : Price p (dawnS x)) :
    Price p (ein dawnMist x) :=
  Sweep.by_gap h ((r.clear x hx).mono hp)

variable [Forecast.Ready]

theorem starts (X) (hx : X ∈ (agenda.stage 0).zone) :
    Price agenda.scale.start (scheme.error scheme.seed X) :=
  let a := in_layer (level_mem 0).1 hx
  show Price (100*toll) (ein dawnMist X.2) from
    r.seed_price (edge_mem a) (by karith [purses.comparison, purses.goal, target_pos])
      (r.seed X.2 a)

theorem cold [BandTheory] (h : ReadyAt i g) (X) (hc : X ∈ (agenda.stage i).cold)
    (hx : X ∈ (agenda.stage i).zone) :
    Price (agenda.scale.goal + 100000 * agenda.scale.fee) (scheme.error g X) := by
  change Price (100*target + 100000*Band.fee) (ein (slice g X.1) X.2)
  have a := edge_mem (in_layer (level_mem i).1 hx)
  have p := r.band _ a (layer_cold (level_mem i) hx hc)
  have near : Filter.EventuallyEq (nhdsZ X.2) (slice g X.1) dawnMist :=
    mem_nhdsZ.mpr (h.cold X.1 X.2 hc)
  rw [Opening.ein_congr near]
  have e : Band.fee ≤ Band.cost := by price []
  exact (r.seed_price a le_rfl p).mono (by karith [e, band_cost, purses.slack,
    purses.comparison, purses.goal, work_pos])

omit r [Forecast.Ready] in
theorem bare_load (f : Radial.Sheet) (X) : scheme.load agenda.scale.Λ f X = 0 :=
  sub_self _

section
variable [BandTheory] [KeeperTheory] [Crew.Theory] [Cal.ZoomTheory] [Pavilion]
  [AxK.Theory] [KerrK.Theory] [Warden.LowTheory] [EE.Theory]

theorem correction (i : ℕ) (hi : i < steps) :
    CorrectionLaw scheme agenda i where
  layout := BandTheory.layout bandOf_ok (level_mem i).1
    (level_next hi) (level_mem _).2 band_cost rfl
  seedTame := tame (fun v _ => r.cheap (r.ready i) v) _
  normal X hx := r.normal (r.ready i) X.1 (in_layer (level_mem i).1 hx)
  bgLift := bg_lift (level_mem i).1
  bgArc := bg_probe (level_mem i).1
  bgTame := tame (g := scheme.background) (fun _ _ hx => Cheap.of_zero (bg_tidy hx)) _
  turns o ho :=
    let h := BandTheory.turns bandOf_ok (level i) (level (i+1)) ho
    ⟨fun X => (h X).take, fun X => (h X).put, fun X _ _ => (h X).conormal,
      fun _ hx hy => bg_turn ho
        (in_layer (level_mem i).1 hx) (in_layer (level_mem i).1 hy)⟩
  lift _ h := (vacuum_width 0 (r.fit h)).lifts.mono (Set.subset_univ _)
  probe _ h := vacuum_on 0 (r.fit h)
    (BandTheory.valid bandOf_ok _ (level_mem i)).test h.probe
  symm _ h X _ := vacuum_symmetric 0 (r.fit h) X
  equivariance _ h o ho X _ _ := vacuum_invariant 0 (r.fit h) h.invariant o ho X
  divergence _ h _ _ _ _ := by rw [r.divergence h]; exact Price.zero
  gain _ _ _ _ _ _ _ _ := by rw [bare_load, bare_load, sub_self]; exact Price.zero

theorem law : SweepLaw scheme agenda :=
  ⟨scale_good, r.ready 0, r.starts, r.correction, fun _ _ _ => r.cold⟩

end

end Receipts

/-! ## Readout -/

abbrev field (g : Radial.Sheet) := slice g 0
abbrev editOf (g) := field g - dawnMist

/-- Solved at this stage. -/
structure Final (i : ℕ) (g : Radial.Sheet) : Prop where
  receipts : Receipts
  ready : ReadyAt i g
  accurate : Accurate scheme (agenda.stage i).zone agenda.scale.goal g

namespace Final

variable {i : ℕ} {g : Radial.Sheet}
variable (f : Final i g)
include f

open Filter

local notation "k" => editOf g
local notation "F" => field g
local notation "zone" => bandOf.layer (level i)
local notation "cold" => bandOf.cold (level i)

theorem uniform : UniformZ work k :=
  let a := Sweep.slice_uniform f.ready.broad 0
  let b := f.receipts.warm
  ⟨a.lifts.sub b.lifts, fun x => (a.hol x).sub (b.hol x)⟩

theorem price : Price (100*toll) k := fun x => f.ready.close (0,x)

theorem track {a : K → Point} (ha : (fun t => (0,a t)) ∈ bandOf.probes (level i)) :
    Arc (k ∘ a) := by
  have h := (f.ready.probe _ ha).sub (f.receipts.warm.watches _
    (bandOf.probes_anti (level_mem i).1 ha))
  exact h

theorem agree (hc : (0,x) ∈ cold) : F =ᶠ[nhdsZ x] dawnMist :=
  mem_nhdsZ.mpr (f.ready.cold 0 x hc)

theorem vanish (hc : (0,x) ∈ cold) : k =ᶠ[nhdsZ x] 0 :=
  (f.agree hc).mono fun _ h => sub_eq_zero.mpr h

theorem outside (hx : x ∉ edge) : k =ᶠ[nhdsZ x] 0 :=
  f.vanish (.inl (fun h => hx (shell_mono (by norm_num : (0.2:K) ≤ 0.34) h)))

theorem source [KeeperTheory] : KSourceM work k := by
  have sym := stationary_slice f.ready.invariant f.ready.symm 0
  refine ⟨sym.sub f.receipts.warm.toKSymM, f.uniform.lifts, f.uniform.hol, ?_⟩
  intro x hx
  have e : x ∈ edge := of_not_not fun n => hx (center (f.outside n))
  exact ⟨by kshore [shell_iff.mp e], by kshore [shell_iff.mp e]⟩

theorem layer_price (hx : x ∈ zone) : Price (100*target) (ein F x) :=
  f.accurate.residual (0,x) hx

theorem layer_gap (hx : x ∈ zone) :
    Price (100*target) (wave F x - wave dawnMist x) := by
  unfold wave
  rw [spin_eq]
  exact f.accurate.gauge 0 x hx

theorem swept [Forecast.Ready] [BandTheory] (hx : x ∈ edge) (hz : -2*B ≤ bandOf.z x) :
    Price (100*target) (ein (dawnMist + k) x) ∧
    Price (100*target) (wave (dawnMist + k) x - wave dawnMist x) := by
  rw [show dawnMist + k = F from add_sub_cancel ..]
  rcases layer_split (X := (0,x)) (level_mem i) hz with h | h
  · exact ⟨f.layer_price h, f.layer_gap h⟩
  have pos : 0 < srad x := by kshore [shell_iff.mp hx]
  have a := f.receipts.band _ hx (mask_cold (X := (0,x)) (level_mem i).1 pos hz h)
  have n := f.agree h
  unfold wave
  rw [Opening.ein_congr n, w_congr n, sub_self]
  exact ⟨(f.receipts.seed_price hx le_rfl a).mono
    (by karith [purses.goal, target_pos]), Price.zero⟩

/-! ### Comparing through the last strip -/

local notation "strip" => bandOf.strip (level i) work

theorem regular (s : Strip) (hs : ForStrip (bandOf.probes (level i)) 0 s) : s.Reg k :=
  ⟨fun U h _ ha m => f.track (hs.paths U h _ ha m),
    f.uniform.lifts.mono (Set.subset_univ _), _, fun y _ => f.price y⟩

variable [Forecast.Ready] [Cal.ZoomTheory] [Pavilion] [AxK.Theory] [Warden.LowTheory]

omit f in
theorem sound (r : Receipts) (hs : (strip x).Short)
    (h : ReadyAt i g) : (strip x).Sound F :=
  let a y (hy : y ∈ (strip x).zone) := in_layer (level_mem i).1 hy.1
  let m := Cheap.mild hs (fun y hy => r.cheap h 0 (a y hy))
  ⟨m.nice, fun _ _ => h.symm _, m.det,
    fun y hy => (r.normal h 0 (a y hy)).mono hs.fee.le, m.pay, m.pay_d, m.pay_dd⟩

variable [KerrK.Theory] [KeeperTheory] [BandTheory]

theorem chamber (hx : x ∈ zone) (clean : Clean x) :
    (strip x).Pays (100*target) k := by
  have v := BandTheory.valid bandOf_ok _ (level_mem i)
  have st := v.strip band_cost _ hx 0
  have hs := st.short
  have a y (hy : y ∈ (strip x).zone) := in_layer (level_mem i).1 hy.1
  have bg := Cheap.mild hs (fun y hy => Cheap.of_zero (bg_tidy (a y hy)))
  have inlet y (hy : y ∈ (strip x).inlet) := f.vanish (v.inlet work x hx y hy 0)
  refine strip_compare (f := dawnMist) (g := F) (Λ := 0) hs bg
    (sound f.receipts hs (f.receipts.ready i))
    (sound f.receipts hs f.ready)
    (f.regular _ st) Price.zero ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have p := clean (in_layer (level_mem i).1 hx) y (a y hy) hy.2
    exact (f.layer_price hy.1).sub ((f.receipts.seed_price
      (edge_mem (a y hy)) le_rfl p).mono (by karith [purses.goal, target_pos]))
  · exact fun y hy => f.accurate.gauge_d 0 y hy.1
  · intro y hy
    change Price _ (k y)
    rw [center (inlet y hy)]
    exact Price.zero
  · intro y hy
    have e : dm k y = 0 := (dm_congr (inlet y hy)).trans (dm_const ..)
    change Price _ (dm k y)
    rw [e]
    exact Price.zero
  · intro y hy
    have e : ddm k y = 0 := (ddm_congr (inlet y hy)).trans (ddm_const ..)
    change Price _ (ddm k y)
    rw [e]
    exact Price.zero

theorem edit : Edit k := by
  refine ⟨f.source, fun _ => f.outside, f.price, fun _ => f.swept, ?_⟩
  intro y p clean
  rcases layer_split (X := (0,y)) (level_mem i)
    (show -2*B ≤ bandOf.z y by kshore [p.bottom, Band.bPos]) with h | h
  · exact (f.chamber h clean y (bandOf.center h work)).mono (by karith [target_pos])
  · rw [center (f.vanish h)]
    exact Price.zero

end Final

theorem Receipts.edit [Forecast.Ready] [BandTheory] [KeeperTheory] [Crew.Theory]
    [Cal.ZoomTheory] [Pavilion] [AxK.Theory] [KerrK.Theory] [Warden.LowTheory] [EE.Theory]
    (r : Receipts) : Edit (editOf scheme.output) :=
  let f := sweep scheme agenda r.law
  Final.edit (i := steps) ⟨r, f.1, f.2⟩

/-! ## Assembly -/

open Harbor

variable
  [Bell] [Aperture] [T.Glide.Early] [D.Geo.Widget] [Press] [Loom]
  [T.Disk.Engine] [Pairs.Registry] [Inset] [Pen.Press] [Pen.Chief]
  [DawnProgram] [Matinee] [Forecast.Ready] [Respond] [Threshold]
  [T.Ridge] [T.Glide.Loop] [T.Bridge.Dawn] [Preview]
  [BackdropFit] [DawnHouse] [DawnShow]
  [Cal.ZoomTheory] [EE.Theory] [AxK.Theory] [KerrK.Theory]
  [ArcTheory] [FilterTheory] [TransferTheory] [ElemTheory]
  [Pavilion] [Crew.Theory] [KeeperTheory] [Warden.LowTheory] [BandTheory]
  [Canals.CarapaceTheory] [Canals.Theory] [Canals.ScreenTheory]
  [GaugeTheory] [SealTheory] [LightTheory] [LightToolsTheory]
  [CRToolsTheory] [BoxTheory] [Fuse.Theory]

theorem exists_pilot : ∃ _ : Morn, Morn.Ready ∧ Morn.Halo ∧ Morn.RawLit ∧ Pilot := by
  have u : Upper := ⟨Matinee.band, Matinee.band_probe⟩
  obtain ⟨_, _, _, b⟩ := (u.receipts smallGround).edit.torch smallGround
  exact b.pilot

@[instance_reducible] def makeMorn : Morn := exists_pilot.choose

attribute [local instance] makeMorn

theorem makeReady : Morn.Ready := exists_pilot.choose_spec.1

theorem makeHalo : Morn.Halo := exists_pilot.choose_spec.2.1

theorem makeRawLit : Morn.RawLit := exists_pilot.choose_spec.2.2.1

theorem makePilot : Pilot := exists_pilot.choose_spec.2.2.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Opening.makeMorn
  SmoothBranching.ADS.Ext.Room.Opening.makeReady
  SmoothBranching.ADS.Ext.Room.Opening.makeHalo
  SmoothBranching.ADS.Ext.Room.Opening.makeRawLit
  SmoothBranching.ADS.Ext.Room.Opening.makePilot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Opening

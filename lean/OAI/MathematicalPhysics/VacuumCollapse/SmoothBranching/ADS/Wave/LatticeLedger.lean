module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeHull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Passage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoGeneric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven

/-!
# Unweighted estimates for the station chart

Reflecting proof; cf. `ADS`, leading station systems (`isynth`, `iprice`).
Here are some estimates **before** considering slowness, small inclination, or
errors between the true packet field and its model.

* `MomentLaw`: moment sampling estimates and consequences.
* `LoftLaws`: basic data and reference estimates.
* `Sh.Near`: small perturbations in `Fits`. Allows even non-slow,
  and even extended tube data.
* `Sh.yoke`: local variations (bud inputs) computed from variations of `Sh`.
* `RawAD`: chart and model estimates. In particular the packet equation
  stays within the banks' bandwidth restrictions, and we identify its
  linearization.

The results here are interfaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-!
## Reading off angular fields from moments

Reflecting proof, cf. ADS synthesis (`isynth`).
We use the following properties:

* The sampling map has no price loss even though the cotangent is
  costly at the sites near the primary site.
* The angular moment targets are very small.
* Trigonometric moments at target ⇒ prescribed field (the nonsingular
  through potential and its derivative).
* All moments at target ⇒ also the condition on impact potential.

Interface `MomentLaw`.
-/

section

namespace MomentVec

structure Rays (r p : ℝ) (ρ : Site → KS2 → K) : Prop where
  evenZ (i : Site) : EvenZ r (ρ i)
  price : Price p ρ
  lifts : Lifts (fun z : Site × KS2 => ρ z.1 z.2)

end MomentVec

namespace Wish

structure Input (r p : ℝ) (W g h : KS2 → K) : Prop where
  W_mem : EvenZ0 r W
  g_mem : EvenZ0 r g
  h_mem : EvenZ0 r h
  price : Price p W ∧ Price p g ∧ Price p h

end Wish

variable [Through] [Wish]

open MomentVec Wish

class MomentLaw : Prop where
  samples {r p ρ q} : Tier r → Rays r p ρ → Dial q →
    OK r (sample q ρ) ∧ Price p (sample q ρ)
  samples_arc {r p ρ q} : Tier r → (∀ t ∈ delta, Rays r p (ρ t)) →
    (∀ t ∈ delta, Dial (q t)) → Arc ρ → Arc q →
    (∀ t ∈ delta, Price 4 (q t - q 0)) →
    Arc (fun t => sample (q t) (ρ t))
  samples_lip {r p ρ q q' u} : Tier r → Rays r p ρ → Dial q → Dial q' →
    Price u (q - q') → Price (p + u - 3 * Jj) (sample q ρ - sample q' ρ)

  targets {r p W g h} : Tier r → Input r p W g h →
    OK r (target W g h) ∧ Price (p + Jj - c 10) (target W g h)
  targets_axial {r p W g h} : Tier r → Input r p W g h →
    KS2.Axial W → KS2.Axial g → KS2.Axial h → Axial (target W g h)
  targets_arc {r p W g h} : Tier r → (∀ t ∈ delta, Input r p (W t) (g t) (h t)) →
    Arc W → Arc g → Arc h → Arc (fun t => target (W t) (g t) (h t))

  field {r p ρ q p' W g h} : Tier r → Rays r p ρ → Dial q → Input r p' W g h →
    trig (sample q ρ) = trig (target W g h) →
    ∀ t n,
      (∫ᶻ i, Through.val (t - q i) (ρ i) n ∂siteZ) =
        W n + K.sin (2*t) * g n ∧
      (∫ᶻ i, Through.time (t - q i) (ρ i) n ∂siteZ) =
        (2 * K.cos (2*t)) * g n
  impact {r p ρ q p' W g h} : Tier r → Rays r p ρ → Dial q → Input r p' W g h →
    sample q ρ = target W g h →
    ∀ n, (∫ᶻ i, (if i = 0 then 0 else Through.impact (-q i) (ρ i) n) ∂siteZ) = h n

end

/-! ## Neighborhoods -/

omit [Loom] in
theorem exactPrice_const0 : ExactPrice 0 const0 := by
  apply ExactPrice.real
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 from zero_lt_two)
  apply ne_of_gt
  linarith only [h]

/-- A price floor for the near-reference estimates in `RawAD`. -/
abbrev apron : ℝ := c 41

variable [Loft]

namespace Sh

structure Near (ext : Bool) (r : ℝ) (x : Sh) : Prop where
  tier : r ∈ acres
  fits : Fits ext r x
  small : Price apron (x - Loft.o)

def yard (ext : Bool) (r : ℝ) : Set Sh := {x | Near ext r x}

/-- Smaller neighborhood, at the scale for actual-map estimates. -/
structure Safe (ext : Bool) (r : ℝ) (x : Sh) : Prop where
  tier : r ∈ acres
  fits : Fits ext r x
  small : Price hullSize (x - Loft.o)

/-- The same scale, with inclination and slowness conditions. -/
structure Coast (r : ℝ) (x : Sh) : Prop where
  tier : r ∈ acres
  regular : Regular r hullSize (x - Loft.o)

end Sh

/-! ## Basic reference data -/

class LoftLaws : Prop where
  regular : Sh.Regular baseTier (-c 40) Loft.o
  f : Loft.o.f = 0
  lam : Loft.o.lam = 0
  t : Loft.o.t = 0
  k : Loft.o.k = 0
  ph : Loft.o.ph = 0

  D : Price 0 Loft.o.D
  mass_zero : Loft.o.σ 0 = Vapor.light
  margins : Vapor.Margins Loft.o.σ

  valid (i : Site) : (Loft.tray i).Valid (decide (i = 0)) (1 + a₁)
  drop (i : Site) : (Loft.tray i).drop.Fits baseTier
  primary : (Loft.tray 0).flag 0 = 0

  tilt_zero : Loft.tilt 0 = 0
  tilt_range (i : Site) : Loft.tilt i ∈ Set.Icc 0 1
  tilt_lifts : Lifts Loft.tilt

  wind_even (i : Site) (j : Clr) : IntK (Loft.wind i j / 2)
  wind_price : Price (-c 40) Loft.wind
  wind_lifts : Lifts Loft.wind

  beta_zero : Loft.beta 0 = primaryβ
  beta_pos (i : Site) : 0 < Loft.beta i
  beta_price : Price (-c 40) Loft.beta
  beta_inv {i : Site} : i ≠ 0 → Price (-c 40) (Loft.beta i)⁻¹
  beta_lifts : Lifts Loft.beta

  H_price : Price 0 Sh.H
  H_lifts : Lifts Sh.H

  time_fits : Bank.Fits Loft.tray false baseTier Loft.timeCol
  tilt_fits : Bank.Fits Loft.tray false baseTier Loft.tiltCol
  ph_fits (j : Clr) : Bank.Fits Loft.tray false baseTier (fun i => Loft.phCol i j)
  time_col : Price (-c 40) Loft.timeCol
  tilt_col : Price (-c 40) Loft.tiltCol
  ph_col : Price (-c 40) Loft.phCol
  vacant (i : Site) (j : Clr) : (Loft.tray i).flag j = 0 → Loft.phCol i j = 0

section
variable [HullLaw] [LoftLaws]
variable {ext : Bool} {r : ℝ} (hr : r ∈ acres)
include hr

theorem Loft.fits : Sh.Fits ext r Loft.o :=
  LoftLaws.regular.fits.weaken base_mem_acres hr hr.1 (by cases ext <;> decide)

theorem Loft.near : Sh.Near ext r Loft.o :=
  ⟨hr, Loft.fits hr, (sub_self Loft.o).symm ▸ Price.zero⟩

theorem Sh.yard_eq :
    yard ext r = (fitsWallet ext r).ball apron Loft.o := by
  ext x
  change Near ext r x ↔ fitsWallet ext r apron (x - Loft.o)
  rw [fitsWallet_iff hr]
  refine ⟨fun h => ⟨h.fits.sub (Loft.fits hr) hr, h.small⟩, ?_⟩
  rintro ⟨hf,h⟩
  exact ⟨hr, sub_add_cancel x Loft.o ▸ hf.add (Loft.fits hr) hr, h⟩

end

section
variable {ext : Bool} {r : ℝ} {x : Sh}

theorem Sh.Safe.near (hx : Safe ext r x) : Near ext r x :=
  ⟨hx.tier, hx.fits, hx.small.mono (by price [])⟩

variable [HullLaw]

theorem Sh.Settled.coast [Vapor] [Through] [Turn] [Wish]
    (hx : x.Settled) : Coast Room.second.hi x :=
  ⟨Room.second.hi_mem, hx.regular.mono Room.second.hi_mem (by price [])⟩

theorem Sh.Coast.wallet (hr : r ∈ acres) (hx : Sh.wallet r hullSize (x - Loft.o)) :
    Coast r x :=
  ⟨hr, ((Sh.wallet_iff hr).mp hx).1⟩

variable [LoftLaws]

theorem Sh.Coast.self_regular (hx : Coast r x) : Regular r (-c 40) x := by
  have ho := LoftLaws.regular.weaken base_mem_acres hx.tier hx.tier.1
  exact sub_add_cancel x Loft.o ▸ (hx.regular.mono hx.tier (by price [])).add ho hx.tier

theorem Sh.Coast.safe (hx : Coast r x) : Safe false r x :=
  ⟨hx.tier, hx.self_regular.fits, hx.regular.price⟩

theorem Sh.Coast.near (hx : Coast r x) : Near false r x := hx.safe.near

end

variable [Vapor]

/-! ## Local variations -/

namespace Sh

variable (v : Sh)

def seed (i : Site) (b : K) : Bud where
  X := v.X i
  lam := v.lam i
  nu := v.nu i
  b := b
  w := 0
  W := v.W

def dotMass (i : Site) : K :=
  difZ Bud.σ (Loft.o.bulb i) (v.seed i 0)

def dotρ (i : Site) : KS2 → K :=
  difZ Bud.ρ (Loft.o.bulb i) (v.seed i 0)

def dotPot : Site → K :=
  Vapor.dpot Loft.o.σ v.dotMass

def dotGap : Site → K :=
  Vapor.dgap Loft.o.σ v.dotMass

def yoke (i : Site) : Bud :=
  v.seed i (v.D - v.dotPot i - v.dotMass i * H i)

end Sh

/-! ## Near-reference bounds -/

variable [Through]

namespace Sh

/-- Raw unweighted estimates for the near inputs. Also used for the calm inputs. -/
structure Ledger (ext : Bool) (r : ℝ) (x : Sh) : Prop where
  price : Price (-c 40) x
  lam : Price apron x.lam

  ρ (i : Site) : EvenZ r (x.ρ i)
  density : Price (-c 41) x.ρ
  lifts : Lifts (fun p : Site × KS2 => x.ρ p.1 p.2)
  energy (i : Site) : integralZ kProb2 (x.ρ i) = x.σ i
  mass (i : Site) : 0 < x.σ i ∧ ExactPrice 0 (x.σ i)

  input : Vapor.Input x.σ x.f
  output : Vapor.Output x.σ x.f
  pot : Price 0 x.pot
  gap (i : Site) : ExactPrice 0 (x.gap i)
  b : Price 0 x.b
  b_lifts : Lifts x.b

  grid : x.grid.Reg (c 111)
  Δ : ExactPrice Jj x.Δ
  Δ_pos : 0 < x.Δ
  u_pos (i : Site) : 0 < x.u i
  primary : ExactPrice (Bb + Jj) (x.u 0)
  ordinary {i : Site} : i ≠ 0 → Price (-(Vv + 2 * Jj)) (x.u i)⁻¹
  scales : Price Vv x.u
  frequencies : Lifts x.freqs

  rate : ExactPrice (-(Vv + Jj)) x.rate
  d0 : ExactPrice (-Jj) x.d0
  offset : Price 0 (x.d0 - const0 * Vapor.mass x.σ)
  speed : Price (-c 111) x.speed
  scale : ExactPrice Ar x.scale

  bulb : Price (-c 42) x.bulb
  joint : Bud.Joint x.bulb Set.univ
  columns : Bank.Fits Loft.tray ext r x.cols
  packet : Bank.Fits Loft.tray ext r x.packet
  packet_price : Price (-c 43) x.packet
  rate_shift {p} {ω : K} (i : Site) : Price p (ω - 1) →
    Price (p - c 49) ((x.calm.bud (ω * Loft.beta i) i).G - (x.bulb i).G)
  moments : MomentVec.OK r x.moment
  moment_price : Price (-c 43) x.moment
  moment_calm : Price (Ar / 4) (x.moment - x.calm.moment)

  field (i g n) :
    (∫ᶻ j, (if j = i then 0 else Through.total (x.q i - x.q j) (x.ρ j) n) ∂siteZ)
      + x.U g (x.q i) n - K.log (x.u i) * x.σ i - x.d0 =
    (x.bud (Loft.beta i) i).pot n + K.sin (2 * x.q i) * g n
  fieldTime (i g n) : i ≠ 0 →
    (∫ᶻ j, (if j = i then 0 else Through.totalTime (x.q i - x.q j) (x.ρ j) n) ∂siteZ)
      + x.U' g (x.q i) n =
    2 * K.cos (2 * x.q i) * g n - gasSize * x.f i / x.Δ

/-- Preservation of arcs. -/
structure Travel (x : K → Sh) : Prop where
  σ : Arc (fun t => (x t).σ)
  ρ : Arc (fun t => (x t).ρ)
  Δ : Arc (fun t => (x t).Δ)
  pot : Arc (fun t => (x t).pot)
  gap : Arc (fun t => (x t).gap)
  grid : Grid.GapArc (fun t => (x t).grid)
  speed : Arc (fun t => (x t).speed)
  rate : Arc (fun t => (x t).rate)
  scale : Arc (fun t => (x t).scale)
  bulb : Arc (fun t => (x t).bulb)
  packet : Arc (fun t => (x t).packet)
  moment : Arc (fun t => (x t).moment)

/-- Linearization in a fitted direction. -/
structure Ticketed (r p : ℝ) (v : Sh) : Prop where
  tangent : Vapor.Tangent (p - c 44) v.dotMass
  density : Price (p - c 44) v.dotρ
  lifts : Lifts (fun z : Site × KS2 => v.dotρ z.1 z.2)
  energy (i : Site) : integralZ kProb2 (v.dotρ i) = v.dotMass i
  evenZ (i : Site) : EvenZ r (v.dotρ i)
  mass : HasDifZ σ Loft.o v v.dotMass
  ρ : HasDifZ Sh.ρ Loft.o v v.dotρ
  gap : HasDifZ (fun x => x.calm.gap) Loft.o v v.dotGap
  pot : HasDifZ (fun x => x.calm.pot) Loft.o v v.dotPot
  bulb : HasDifZ (fun x => x.bulb) Loft.o v v.yoke
  packet : HasDifZ (fun x => x.packet) Loft.o v
    (fun i => difZ Bud.G (Loft.o.bulb i) (v.yoke i) + v.cols i)

/-- Estimates for compensation fields. -/
structure Anemone (r : ℝ) (f : Site → KS2 → K) : Prop where
  evenZ (i : Site) : EvenZ r (f i)
  price : Price (-2 * Jj) f
  lifts : Lifts (fun z : Site × KS2 => f z.1 z.2)

end Sh

class RawAD : Prop where
  calm {ext r x} : Sh.Near ext r x → Sh.Near ext r x.calm
  ledger {ext r x} : Sh.Near ext r x → Sh.Ledger ext r x
  travel {ext r x} : Arc x → Set.MapsTo x delta (Sh.yard ext r) → Sh.Travel x
  ticket {ext r p v} : r ∈ acres → Sh.Fits ext r v → Price p v → Sh.Ticketed r p v
  base : Loft.o.packet = 0
  mass {ext r x} : Sh.Safe ext r x →
    Price (hullSize - c 47) (x.σ - Loft.o.σ)
  pot {ext r x} : Sh.Safe ext r x →
    Price (hullSize - c 47) (fun i => (x.bud (Loft.beta i) i).pot - (Loft.o.bulb i).pot)

  fields {ext r x g} : Sh.Near ext r x → EvenZ r g → Price 0 g →
    Sh.Anemone r (fun i => x.U g (x.q i)) ∧ Sh.Anemone r (fun i => x.U' g (x.q i))
  fields_arc {ext r x g} : Arc x → Set.MapsTo x delta (Sh.yard ext r) → Arc g →
    Arc (fun t i => (x t).U (g t) ((x t).q i)) ∧
    Arc (fun t i => (x t).U' (g t) ((x t).q i))

/-! ## Chart passage to the physical waves -/

namespace Sh

variable (x : Sh)

def z (i : Site) : K := K.sqrt (x.lam i)

/-- With waves divided for satellite occupation. -/
def day : Boat where
  grid := x.grid
  speed := x.speed
  x := x.X

/-- With waves undivided; used with nonnegative occupation. -/
def boat : Boat :=
  { x.day with x := Bank.inflate x.z x.X }

/-- For the packet approximation we also vary the rotation speed. -/
def sloop (ω : K) : Boat :=
  { x.day with speed := { x.speed with Ω := (ω*x.rate) • axisZ } }

omit [Through] in
theorem sloop_one : x.sloop 1 = x.day := by
  rw [sloop, one_mul]
  rfl

end Sh

/-! ## Applying the moments -/

namespace Sh

variable {ext : Bool} {r : ℝ} {x : Sh}

theorem Ledger.rays (hx : Ledger ext r x) : MomentVec.Rays r (-c 41) x.ρ :=
  ⟨hx.ρ, hx.density, hx.lifts⟩

variable [RawAD]

theorem Near.ledger (hx : Near ext r x) : Ledger ext r x :=
  RawAD.ledger hx

variable [Turn] [TurnLaw]

section
omit [Loft] [Vapor] [Through] [RawAD]

theorem axial_g (x : Sh) : KS2.Axial x.g := TurnLaw.cmd_axial.smul _

theorem axial_h (x : Sh) : KS2.Axial x.h := TurnLaw.imp_axial.smul _

theorem evenZ_g (x : Sh) : EvenZ0 baseTier x.g := TurnLaw.cmd.smul _

theorem evenZ_h (x : Sh) : EvenZ0 baseTier x.h := TurnLaw.imp.smul _

end

theorem Near.price_g (hx : Near ext r x) : Price (0.9 * Ar) x.g :=
  (hx.ledger.scale.price.smul TurnLaw.cmd_price).mono (by price [])

theorem Near.price_h (hx : Near ext r x) : Price (0.9 * Ar) x.h :=
  (hx.ledger.scale.price.smul TurnLaw.imp_price).mono (by price [])

theorem Near.cross_input (hx : Near ext r x) {ext' r' y} (hy : Near ext' r' y) :
    Wish.Input r (-c 40) x.W y.g y.h :=
  have hp : -(c 40 : ℝ) ≤ 0.9 * Ar := by price []
  ⟨hx.fits.W, y.evenZ_g.weaken hx.tier.1, y.evenZ_h.weaken hx.tier.1,
    eye_W.price hx.ledger.price, hy.price_g.mono hp, hy.price_h.mono hp⟩

theorem Near.input (hx : Near ext r x) : Wish.Input r (-c 40) x.W x.g x.h :=
  hx.cross_input hx

variable [Wish] [MomentLaw]

theorem Near.vanish (hx : Near ext r x) {ext' r' y} (hy : Near ext' r' y)
    (hm : x.moment.trig = (Wish.target x.W y.g y.h).trig) :
    x.U y.g = 0 ∧ x.U' y.g = 0 := by
  have h := MomentLaw.field (acres_tier hx.tier) hx.ledger.rays
    hx.ledger.output.dial (hx.cross_input hy) hm
  constructor
  · funext t n
    exact sub_eq_zero.mpr (h t n).1.symm
  · funext t n
    exact sub_eq_zero.mpr (h t n).2.symm

theorem Near.impact (hx : Near ext r x) (hm : x.moment = Wish.target x.W x.g x.h) :
    x.fieldImpact = x.h :=
  funext (MomentLaw.impact (acres_tier hx.tier) hx.ledger.rays
    hx.ledger.output.dial hx.input hm)

end Sh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

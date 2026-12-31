module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Target
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Blink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnText
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Ribbon

/-!
# Firing the transition burner

The step extinguishing the G channels, during axial acquisition (ADS `dann`,
F.D10). Here we specify the G earnings to clear and the space of bids to
use to clear them.

A response reads a full mode: slot label must be purely G on one spoke,
and we listen to the mean in χ. We pair up with a G wave polarization
and strip off its demodulation fee. This permits analytic-width control
and a shear condition on the bids. It suffices for the tester by
covariance, secular classification and the buzz showing.

See also `Microwave.Blink` for the analogous optical jet objective (also
used later).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Aurora Engine.Kiln Engine.Microwave
open G.Head G.Lyre
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom] {m : Menu} {b : Book}

/-- Burner age (including for earnings and bids). -/
def age := Age.cut 0.6

/-- Burner price. -/
abbrev fee (b : Book) : ℝ := b.f * b.page.v 233.65

/-- Central burning dates. -/
def central (x : K) : Prop :=
  max (-0.06 - x) 0 ≺ₖ₀ (1:K) ∧ max (x - 0.06) 0 ≺ₖ₀ (1:K)

/-- Pocket spot to listen for G. -/
def Spot (j : Jar b) (h : G.Hue b.page) : Set (KV 4) :=
  {p | b.Shutter p ∧ j.soft (b.ann.pocketChart p) h}

/-- A chart pin, used where a skin window covers the point. -/
def pin (σ : Skin m) (h : G.Hue m) (X : KV 4) : DSL.Coord K :=
  Classical.epsilon (fun a => Attached (σ.b.wing h) a ∧ (σ.b.chart h).pos a = X)

/-- The badge for a cutting target. -/
def badge (σ : Skin m) (t : Target m) (X : KV 4) (i : Fin 2) : KM :=
  σ.kit.badge t.hue (σ.b.vel t.pool t.vertex) i (pin σ t.hue X)

/-- Reading a density at a spot. -/
def ear (j : Jar b) (σ : Skin b.page)
    (t : Target b.page) (k T z v : K) (p : KV 4) (F : KM) : Fin 2 → KC :=
  let X := b.ann.pocketChart p
  if k ≠ 0 ∧ p ∈ Spot j t.hue then
    fun i => j.dyeG (Sky.rest v, 0, X) (t.spoke k T z) * EE.pair (badge σ t X i) F
  else 0

/-- Bids on G channels: target, knot, tick, mask harmonic; spectator, pocket. -/
abbrev Rx (m : Menu) :=
  Target m → K → K → K → K → KV 4 → Fin 2 → KC

/-- Reading the full response on a spoke. -/
def hear [E.Size] [Socket] (j : Jar b) (σ : Skin b.page) (F : Packet b.page) : Rx b.page :=
  fun t k T z v p =>
  if IntK k ∧ IntK T ∧ IntK z then
    ear j σ t k T z v p
      (Clock.mode (F (Sky.rest v)) (enc 0 (t.spoke k T z) 0) (b.ann.pocketChart p))
  else 0

/-- Admissible bids for G channels. -/
structure Rx.Valid (j : Jar b) (r : Rx b.page) : Prop where
  supp {t k T z v p} : r t k T z v p ≠ 0 →
    IntK k ∧ IntK T ∧ IntK z ∧ k ≠ 0 ∧
    RawBudget b.f j.g 0 (t.spoke k T z) ∧
    p ∈ Spot j t.hue ∧ j.hard .cut (b.ann.pocketChart p) t.hue ∧
    central (j.a.day p)
  lifts (t) : LiftsOn (fun w : K × K × K × K × KV 4 =>
      r t w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)
    {w | IntK w.1 ∧ IntK w.2.1 ∧ IntK w.2.2.1}
  real (t k T z v p i) : r t (-k) (-T) (-z) v p i = star (r t k T z v p i)
  text (t k T z i) : Text.Valid b (fun v p => r t k T z v p i) (age.widths b)
  period {y} : T.Glide.Turn y → ∀ t k T z v p,
    r t k T z v (p + Pi.single 3 (b.ann.a * y)) = r t k T z v p
  slow (t) {k T z} : IntK k → IntK T → IntK z → ∀ v p i,
    Slow (b.f * t.hue.band.pulse) fun n =>
      KC.wave (n * (k * j.g.pool t.pool + T / j.g.mesh t.hue)) *
        r t k T (z+n*k) v p i

/-- G coverage of the cutting slots. -/
structure Wick (j : Jar b) : Prop where
  works {c t} : j.a.works c (.cut t) → Age.book j.a c (.cut t) ∧
    ∀ ⦃p⦄, b.Shutter p → p ∈ Glass.window b.d (j.a.y c) →
      j.soft (b.ann.pocketChart p) t.hue
  schedule {c t p} : j.a.purpose c = .cut → p ∈ Glass.window b.d (j.a.y c) → b.Shutter p →
    j.soft (b.ann.pocketChart p) t.hue → j.hard .cut (b.ann.pocketChart p) t.hue →
    j.a.works c (.cut t)
  late {X h} : j.soft X h → j.hard .late X h
  ap {X h} : j.soft X h → b.dial.Admit b.ann 810 X
  span {p q h} : b.Shutter p → b.Shutter q → Price b.d (q 3 - p 3) →
    (j.soft (b.ann.pocketChart p) h ↔ j.soft (b.ann.pocketChart q) h) ∧
    (j.soft (b.ann.pocketChart p) h → ∀ st,
      (j.hard st (b.ann.pocketChart p) h ↔ j.hard st (b.ann.pocketChart q) h))

open scoped Matrix
open T.Glide Rotate

section

variable (j : Jar b) (σ : Skin b.page) (h : G.Hue b.page)

local notation "pin₀" => pin σ h ∘ b.ann.pocketChart
local notation "U" => σ.kit.du h ∘ (pin₀)
local notation "C" => σ.kit.cov h ∘ (pin₀)
local notation "A" => σ.kit.amp h ∘ (pin₀)

/-- Eligibility packet for a color. -/
structure Pitchfork : Prop where
  slide {p} : p ∈ Spot j h → ∀ t z, T.Glide.slide t z p ∈ Spot j h
  wide {p} : p ∈ Spot j h → box ((age.widths b).pocket b) p ⊆ Spot j h
  lifts : LiftsOn U (Spot j h) ∧ LiftsOn C (Spot j h) ∧ LiftsOn A (Spot j h)
  hol {p} : p ∈ Spot j h →
    let D := box ((age.widths b).pocket b) p
    Hol U D ∧ Hol C D ∧ Hol A D
  amp {p} : p ∈ Spot j h → ExactPrice 0 ((A) p)
  turn {p} : p ∈ Spot j h → ∀ t z,
    let q := T.Glide.slide t z p
    let M := (Iso.az (t * b.ann.pocketUnit * b.ann.red) (z * b.ann.pocketUnit / 3)).m
    (U) q = M *ᵥ (U) p ∧ (∀ i, (C) q i = M *ᵥ (C) p i) ∧ (A) q = (A) p

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre

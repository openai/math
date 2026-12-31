module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Company
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayWharf

/-!
# Bridge: transition modes in the annular solves

This file: the interface to the solver using the wide G packet.

*`Wharf.Good`* plays in the annular solves the role played by a
grade in the grammar of the ordinary solves. Throughout we are
working with the full bank of Fourier modes on the solver clock, but
often with a restriction: no other frequencies besides transition
frequencies, or only a specific extra frequency (of the axis clock).
The extra frequency is brought in by a *twist*.

The Good fields are especially relevant in activation. Nonlinear
interactions with knots, mask frequencies etc. may take place deep
inside the mechanism for producing the Good fields. Categorical
description of that mechanism is not needed by the solver;
we will rely on a few key properties of Good. In particular:

* membership for newly infused markers;
* even with a twist, effective operators act on the active modes
  and keep their eligibility;
* though we do **not** assert summability with arbitrary multipliers,
  we do have a synthesis criterion by blocks, and certain block
  multipliers are available.

The statements here make sense independently of the solver; this
is what we supply on the G slice.

Compare ADS `dann` (transition and aperture system),
F.C (marker systems in a band of chord lengths).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Geo Head Lyre DSL

variable [Request] [Design] [Forecast] [E.Size]

/-- Admission criterion for waves. -/
class Bank where
  good [Zoom] {i : Issue} (g : Wharf i) : Reel i.menu → Prop

variable [Zoom]

namespace Reel

abbrev Backdrop := KV 3 × K4 → KC
abbrev Weather := Palette Unit (Fin 3)

abbrev Frame (m : Menu) := KV 3 × Mode m K × K4 → KM
abbrev Club (m : Menu) := Reel m → Prop

variable {m : Menu}

/-- Full Fourier coefficient as a clock-free field. -/
abbrev mode (y : Reel m) (k : Mode m K) : Backdrop := Clock.mode (faceUp y) k

/-- No zero-score mode. -/
def Loud (y : Reel m) : Prop :=
  ∀ k, CartInt k → mode y k ≠ 0 → score k ≠ 0

def still (p : Backdrop) : Reel m := fun z => p (z.1, z.2.2)

def dx (j : Fin 4) (y : Reel m) : Reel m :=
  fun (a, θ, x) => difZ (fun x => y (a, θ, x)) x (Pi.single j 1)

/-- A movement for an earlier palette. -/
def move (e : Weather) (r : Move) (y : Reel m) : Reel m :=
  fun (a, θ, x) => r.op (e.rule () a) (fun v => y (a, θ, v)) x

/-- Playing a kernel at every sky coordinate. -/
def play (t : Axis.Kernel (Fin (dim m))) (y : Frame m) : Frame m :=
  fun z => t.play (fun p => y (z.1,p)) z.2

abbrev Stable (V : Club m) : Prop :=
  Hull.Stable (fun y => V (y ()))

abbrev Admit (V : Club m) (y : Frame m) : Prop :=
  ∀ i j, V (fun p => y p i j)

end Reel

open Reel (Backdrop Club)

namespace Wharf
variable {i : Issue} (g : Wharf i)

abbrev Good [Bank] : Club i.menu := Bank.good g

/-- At each sounding mode, the whole block of coefficients comes
from one field in V by a cold multiplier, possibly with one mask
frequency denominator. -/
def Blocks (V : Club i.menu) (y : Reel i.menu) : Prop :=
  ∀ k, CartInt k → Reel.mode y k ≠ 0 →
    ∃ z, V z ∧ ∃ p, g.Cold p ∧ (
      (∃ c : KC, ∀ r, CartInt r → Cipher.Alike (score r) (score k) →
        Reel.mode y r = c • (p * Reel.mode z r)) ∨
      (∃ c : KC, ∃ h, h ∉ (score k).pegs ∧ ∀ r, CartInt r →
        Cipher.Alike (score r) (score k) →
        Reel.mode y r = (c / (score r).mask h) • (p * Reel.mode z r)))

/-- Invariants of a class. -/
structure Works (V : Club i.menu) : Prop where
  stable : Reel.Stable V
  dry {f} : V f → g.Dry f
  dx {f} : V f → ∀ j, V (Reel.dx j f)
  cold {p f} : g.Cold p → V f → V (Reel.still p * f)
  blocks {f} : Lifts f → Clock.Periodic (faceUp f) → g.Blocks V f → V f

/-- Extra frequency and modulation on a lit zone. -/
structure Twist where
  η : K
  z : Backdrop
  lit : Set K4

/-- Trivial twist. -/
def blank : Twist := ⟨0, 1, Set.univ⟩

variable (t : Twist)

/-- Modulation and extra frequency; use this as a multiplicative field. -/
def Twist.paint {m : Menu} : Reel m :=
  fun p => KC.wave (t.η * whistle p.2.1) * t.z (p.1, p.2.2)

/-- Before modulation: good and supported in the zone. -/
def Paints [Bank] : Club i.menu :=
  fun y => ∃ f, g.Good f ∧ (∀ z, f z ≠ 0 → z.2.2 ∈ t.lit) ∧ y = t.paint * f

/-- Active fields at this twist. -/
abbrev Plays [Bank] : Club i.menu :=
  fun y => g.Paints t y ∧ Reel.Loud y

variable [Flute]

abbrev toll (_g : Wharf i) := i.y.f * (db i.menu * 1e8)
abbrev short (_g : Wharf i) := i.y.f * (db i.menu * c 7)

/-- Credentials to work with a twist. -/
structure Ready : Prop where
  int : IntK t.η
  band : g.skin.band t.η
  uniform : UniformZ g.toll t.z
  trivial : t.η = 0 → t.lit = Set.univ ∧ t.z = 1
  unit (a x) : x ∈ t.lit → t.z (a,x) * star (t.z (a,x)) = 1
  off {x} : x ∉ t.lit → NearZ x (t.litᶜ)
  apron {x} : t.η ≠ 0 → x ∈ t.lit ∩ g.skin.site → x ∈ g.skin.apron
  ratio (a) : ∃ c : KC, ∀ x ∈ t.lit ∩ g.skin.site,
    star (g.skin.xi t.η x) * t.z (a,x) = c
  dx (j) : ∃ p, g.Cold p ∧ ∀ a x, x ∈ t.lit →
    difZ (fun y => t.z (a,y)) x (Pi.single j 1) = p (a,x) * t.z (a,x)

/-- Credentials for transmission through a faster palette's edges. -/
structure Mate (e : Reel.Weather) : Prop where
  quality : ∃ q l cost, e.Quality q l cost ∧ q ≤ g.toll ∧ l ≤ g.toll
  installed : ∃ W, e.band ≤ W ∧ e.Installed W (fun f => g.Cold (f ()))
  band : e.band ≤ Wx.extra i.y
  portrait : Portrait.On i.priceTag i.area i.look e (fun f => g.Cold (f ()))

variable [Bank]

/-- Properties at a twist. -/
structure PaidTwist : Prop where
  paints : g.Works (g.Paints t)
  plays : g.Works (g.Plays t)
  fine {y} : g.Plays t y → ∀ a, g.skin.plan.Fine (fun z => y (a,z))
  echo {y e r} : g.Plays t y → g.Mate e → Move.Legal e.band r →
    g.Plays t (Reel.move e r y)
  long {y e r} : g.Plays t y → g.Mate e → Move.Legal e.band r → Low g.short r.scale →
    Reel.move e r y = 0
  buzz {y} : Reel.Admit (g.Plays t) y →
    Reel.Admit (g.Plays t) (Reel.play g.skin.kit.buzz y)
  C {y} : Reel.Admit (g.Plays t) y →
    Reel.Admit (g.Plays t) (Reel.play g.skin.kit.harp.C y)
  T {y} : Reel.Admit (g.Plays t) y →
    Reel.Admit (g.Plays t) (Reel.play g.skin.kit.harp.T y)

/-- An individual marker (field order as here). -/
def draw (e : Leaf i.menu) (I : Ink (Fin 3)) : Reel.Frame i.menu :=
  fun (a, θ, x) => g.yard.seed i.post e I (θ,a,x)

variable [Camera]

structure Certified : Prop extends g.Works g.Good where
  grows {f} : g.Good f → g.yard.Grows (faceUp f)
  raw : g.idle = false → ∀ {f}, g.Dry f → g.yard.Grows (faceUp f) → g.Good f
  one : g.Good 1
  mul {f h} : g.Good f → g.Good h → g.Good (f * h)
  still {p} : g.Good (Reel.still p) ↔ g.Cold p
  mean {f} : g.Good f → g.Cold (Reel.mode f 0)
  mono {h} : Wharf.Valid h → g.idle = true → h.idle = true →
    g.Allows h → ∀ {f}, g.Good f → h.Good f
  blank : g.Ready blank
  twist {t : Twist} : g.Ready t → g.PaidTwist t
  marker : g.idle = true → ∀ {e I}, g.Send e I →
    Reel.Admit g.Good (g.draw e I) ∧ Reel.Admit g.Good (star (g.draw e I))

end Wharf

variable [Flute] [Camera] [Bank]

/-- G module of the annular solver. -/
class Bridge : Prop where
  certify [Zoom] {i : Issue} {g : Wharf i} : g.Valid → g.Certified

namespace Wharf

variable {i : Issue} {g : Wharf i}

theorem Valid.certified [Bridge] (h : g.Valid) : g.Certified :=
  Bridge.certify h

end Wharf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

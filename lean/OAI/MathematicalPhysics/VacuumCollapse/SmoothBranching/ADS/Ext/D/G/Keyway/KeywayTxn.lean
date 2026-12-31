module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Playback
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Press

/-!
# Packet payout

Two related contracts:

* Reading a physical transaction (matched pair/group of the lines of
  the seeded experiment, through a quiet sleeve);
* Writing data into transactions, physical **or** optical.

Compare ADS dann / F C12 on accessing physical transactions and
measuring a negligible energy change with optical effect. We leave the
special combinations for the optical transactions to the pole
analysis. Here we only require the scalar writing rule for them.

We give per-shot results. Thus for instance the agreements on ordered
payouts in `Shows` can be tested on the boosted axis, and the quiet
condition confines us to a neighborhood of that axis. No agreement of
commands across different shots (even with same color) is required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical Matrix

open Lyre Head DSL Dict

variable [Request] [Design] [Forecast]

section Rates

variable [Zoom] (y : Slip)

abbrev wage : ℝ := y.f * (db y.page * c 6.5)
abbrev gain : ℝ := y.f * (db y.page * c 6.9)
abbrev bill : ℝ := y.f * (db y.page * c 9.1)

end Rates

namespace Txn

variable [Zoom] [Flute] {i : Issue} (x : Shot i)

abbrev Pol := Fin 24 → Fin 2
abbrev Mat := Matrix (Fin 2) (Fin 2) KC

/-- In these shots the label is held fixed along the boosted axis. -/
abbrev atPoint (r : K) : Coord K := (x.l,r)

abbrev Tint (z : K4) : Prop := x.y.tint x.h (x.a z) = 1

section Strip

variable {n : ℕ} (g : Ticket i.menu n) (J : SkyInk) (Y : K → Mount.Track n)

/-- Energy from this experiment, before the overall boost-unit factor. -/
def energy : MF :=
  (x.p.strip i.post g J Y).mean x.s

/-- Payout (phase and inputs). -/
def billing (z : K4) : KC :=
  let L := x.p.strip i.post g J 0
  L.avg (fun t =>
    (L.line t).payment z * ∏ j, x.p.color i.post g J t j z)

/-- One admissible energy result at this shot. -/
def Run (T : MF) : Prop :=
  ∃ Y, x.p.Projected i.post g J Y ∧ T = energy x g J Y

end Strip

section Chirp
variable (i) (h : Hue i.menu)

abbrev bandwidth := 8 * (i.y.f * h.band.gap)
abbrev fee := (tariff i.menu i.y.f).p
abbrev spindle := i.roll.spindle h
abbrev wing := i.roll.wing h
abbrev warp := (wing i h).warp

/-- Second derivative of Legendre phase. -/
def gainAt (l : Launch K) (v : K) : K :=
  difZ (warp i h).g (l,v) (0,1)

/-- Payload criteria for a chirp, already incorporating any phase for a shift. -/
structure Wave (f : K → KC) : Prop where
  band : PhaseBand 0 (bandwidth i h) f
  support {v} : f v ≠ 0 → |v| ≤ 1
  price (v) : Price (-(fee i / 2)) (f v)

/-- recipe includes the division by the pulse mass. -/
def stamp (e : Synth.Recipe) (l : Launch K) (f : K → KC) :=
  e.run (gainAt i h l) f

/-- Ink value. -/
def ink (e : Synth.Recipe) (l : Launch K) (f : K → KC) (v : K) : KC :=
  KC.phase (i.roll.chirp h * (wing i h).leg (l,v)) * stamp i h e l f v

variable {i}

/-- Target waveform with shift payment at coordinate `r`. -/
def signal (pool : Pool i.menu) (f : K → KC) (r : K) : KC :=
  let w := wing i x.h
  let a := atPoint x r
  KC.phase (contract (w.w 0 a) (i.roll.shift pool)) * f (w.warp.slope a)

/-- Recipe claim. To read the target at a point we use the launch
ink everywhere in slope (one launch only). -/
structure Etches (i : Issue) (h : Hue i.menu) (e : Synth.Recipe) : Prop where
  price (l) {f} : Wave i h f → ∀ v, Price (-(fee i)) (ink i h e l f v)
  reads (x : Shot i) : x.h = h → ∀ {f}, Wave i h f →
    ∀ {J : SkyInk}, J x.σ x.l = ink i h e x.l f →
    ∀ {r}, Solo.axis r ∈ x.s.D → Tint x (Solo.axis r) →
    ∀ g : Ticket i.menu 24,
      Price x.s.h (billing x g J (Solo.axis r) - signal x g.pool f r)

end Chirp

section Readout

open Solo

/-- Aperture for physical transactions. -/
structure Stage (A : Set K4) (q : ℝ) : Prop where
  quiet : x.s.Quiet A q
  reserve : 10^8 * x.s.N ≤ q
  stable : Stable A x.s.R x.s.p
  chord {r} : axis r ∈ A → Set.MapsTo axis (x.s.chord (axis r)) A
  tint {z} : z ∈ A → Tint x z

/-- Nearly divergence free. -/
def Clean (A : Set K4) (q : ℝ) (T : MF) : Prop :=
  Width x.s.D x.s.R x.s.w T ∧
    ∀ z ∈ A, Price (q - 10^6 * x.s.N) (EE.Spot.divDen x.s.bg T z)

/-! ### Iso -/

/-- Constant-amplitude coefficient. -/
def soloInk (i : Issue) (h : Hue i.menu) (a : KC) : KC :=
  a / (-2 * (Tape.pairMass i.roll h i.post : KC))

/-- Iso readout at amplitude a. -/
structure Sings (A : Set K4) (q : ℝ) (v : Fin 2 → KC) (a : KC)
    (T : MF) : Prop where
  clean : Clean x A q T
  stress {r} : axis r ∈ A →
    let k := x.s.mom v 1 (axis r)
    Price (100 * gain i.y)
      (Stress.stress x.s T (axis r) - a • Matrix.vecMulVec k k)
  trace {r} : axis r ∈ A →
    Price (x.s.N - bill i.y) (Stress.trace x.s T (axis r))
  tilt {r} : axis r ∈ A →
    Price (x.s.N - bill i.y) (Stress.tilt x.s v T (axis r))

/-! ### Stress -/

abbrev Axis := Fin 3
abbrev Order := Axis × Pol × Bool

def sign (o : Order) : KC := if o.2.2 then 1 else -1

def offset (o : Order) : Fin 4 := if o.2.2 then o.1.succ else 0

def ticket (i : Issue) (o : Order) : Ticket i.menu 24 :=
  .turn (offset o) o.2.1

/-- Matrix slot targeted via this offset pair. -/
def slot (d : Axis) (M : Mat) : KC :=
  ![M 0 0, M 1 1, M 0 1] d

variable [Pen.Press]

/-- Physical dictionary coefficient in the current polarization. -/
def dual (i : Issue) (h : Hue i.menu) (a : Coord K) (word : Pol) : K :=
  let f := Pen.Press.family false
  Synth.physical f.u f.wt (i.roll.gInv h a) ((wing i h).pol 0 a) ![1,0] word

/-- Target billing. Independent of sign. -/
def pay (o : Order) (M : Mat) (r : K) : KC :=
  (2 / KC.I * (x.s.amp (axis r)^22)⁻¹ / (i.roll.offset : KC)) *
    dual i x.h (atPoint x r) o.2.1 * slot o.1 M

def net (t : Order → MF) : MF :=
  ∑ o, sign o • t o

/-- Successful orders. -/
structure Shows (A : Set K4) (M : K → Mat) (t : Order → MF) : Prop where
  symm {r} : axis r ∈ A → (M r).IsSymm
  price {r} : axis r ∈ A → Price 0 (M r)
  run (o) : ∃ J, Run x (ticket i o) J (t o) ∧
    ∀ r, axis r ∈ A →
      Price x.s.h (billing x (ticket i o) J (axis r) - pay x o (M r) r)

/-- Readout, including screen moment modulo chirp direction. -/
structure Says (A : Set K4) (q : ℝ) (M : K → Mat)
    (T : MF) : Prop where
  clean : Clean x A q T
  stress {r} : axis r ∈ A →
    Price (-x.s.N + 100 * bill i.y) (Stress.stress x.s T (axis r))
  trace {r} : axis r ∈ A →
    Price (100 * gain i.y) (Stress.trace x.s T (axis r))
  turn {r} : axis r ∈ A → ∃ z : KC,
    Price (100 * gain i.y)
      (Stress.turn x.s T r - M r - z • (1 : Mat))

end Readout

end Txn

namespace Txn

class Theory [Pen.Press] [Flute] : Prop where
  etch [Zoom] {i : Issue} (h : Hue i.menu) :
    i.Credible → ∃ e, Etches i h e
  solo_price [Zoom] {i : Issue} (h : Hue i.menu) {a} :
    i.Credible → Price 0 a → Price (-(fee i)) (soloInk i h a)
  sings [Zoom] {i A q} (x : Shot i) {d J T a} :
    Price 0 a → Stage x A q → Run x (.pair d) J T →
    (∀ v, J x.σ x.l v = soloInk i x.h a) →
    Sings x A q (Pen.Print.iso d) a T
  speaks [Zoom] {i A q} (x : Shot i) {M t} :
    Stage x A q → Shows x A M t →
    Says x A q M (net t)

end Txn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

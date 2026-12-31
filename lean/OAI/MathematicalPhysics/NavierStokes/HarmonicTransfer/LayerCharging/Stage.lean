module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingDial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.VacuumBankSolution


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField
open scoped FastPack

abbrev Stack (α : Type) := Block → Strip → α

def SameFront {α : Type} (x x' : Stack α) : Prop :=
  ∀ b, b < .reserve → ∀ s, x b s = x' b s

abbrev Co (α : Type) := α × α × α

namespace Co

variable {α : Type}

abbrev a (h : Co α) := h.1
abbrev b (h : Co α) := h.2.1
abbrev i (h : Co α) := h.2.2

def map {β : Type} (f : α → β) (h : Co α) : Co β := (f h.a, f h.b, f h.i)

def All (p : α → Prop) (h : Co α) : Prop := p h.a ∧ p h.b ∧ p h.i

def vel [Ring α] (h : Co α) (u : α) : α := (1 + h.a) * u + h.b

variable [Scale]

def flux [Ring α] [Module 𝓡 α] (h : Co α) (u : α) : α :=
  (1 / 2 : 𝓡) • ((1 + h.a) * u ^ 2) + h.b * u + h.i

end Co

variable [Scale] [Params] [FarApart]

abbrev Coeff := Co Echo
abbrev Chorus := Stack Echo

/-- Stress parameter, excess density profile. -/
abbrev Load := 𝓡 × Chorus

class Protocol where
  /-- Nonphysical inputs allowed. The first Bool, `slow`, requests the
  better time rate (and absent angular deviations); the second, `red`,
  allows bigger inputs on reserves. -/
  Valid : Bool → Bool → Load → Prop
  /-- Profile for the stress (square of string cutoff). -/
  thread : Stack Plain

export Protocol (Valid thread)

/-- Width budget on reserves, before speed, geometry and slack factors. -/
def purse (red : Bool) : ℝ :=
  if red then scalePowerNorm (-5000) else scalePowerNorm (-10000)

omit [Scale] [Params] [FarApart] in
theorem purse_positive (red) : 0 < purse red := by unfold purse; split <;> exact Real.exp_pos _

/-- Amplification allowance (for angular deviations). -/
def gain (b : Block) : ℝ :=
  if b < .reserve then scalePowerNorm 22000 else 1

/-- Uniform budget on speeds. -/
abbrev vmax : ℝ := scalePowerNorm 1.00001

/-!
## Momentum-solver variables in charging and quieting

See Paper II A4 and A6. The `Play` operator computes induced momentum,
phase for angular profiles, and width, given the coefficients in the
Hamiltonian and an excess profile.
-/

/-- Plain reference momentum, continuity factor (the arclength
derivative of phase in the angular region), and baseline small
positive width (per unit cell coordinate).
Produced by a solver that also does interpolation over the clear
corridors. -/
structure Blank where
  ub : Plain
  k : Plain
  low : Plain

/-- The `phase` field is the periodic part (unwrapped phase would add
angle period times the label ξ). `u` is the momentum; `D`, the width. -/
structure Note extends Blank where
  phase : Plain
  u : Echo
  D : Echo

structure Blank.Disc (p : 𝓡 → Blank) : Prop where
  ub : AnalyticDisc.Disc (fun z => (p z).ub)
  k : AnalyticDisc.Disc (fun z => (p z).k)
  low : AnalyticDisc.Disc (fun z => (p z).low)

structure Note.Disc (p : 𝓡 → Note) : Prop extends Blank.Disc (fun z => (p z).toBlank) where
  phase : AnalyticDisc.Disc (fun z => (p z).phase)
  u : AnalyticDisc.Disc (fun z => (p z).u)
  D : AnalyticDisc.Disc (fun z => (p z).D)

class Play where
  /-- Arguments on each strip: excess profile, calibration constant,
  Hamiltonian coefficients. -/
  play : Block → Strip → Echo → 𝓡 → Coeff → Note

export Play (play)

/-- Through-primitive mechanism (also used for quiet observables).
The input consists of the phase and the lifted source. Output:
the angular mean-free part of the primitive, and the plain
source that remains. -/
class Riff where
  Tuned : Block → Strip → Plain → Prop
  riff : Block → Strip → Plain → Echo → Echo × Plain

export Riff (Tuned riff)

/-!
## Chart symbols on films

Paper II A4.4. Evaluate any admissible geometric symbol (of the kind
used to bound the Hamiltonian coefficients on a formal film, but also
including such quantities as the two physical coordinates). We do
this even on lifted angular profiles and in packet algebra.
-/

class Meter where
  /-- Geometry on a graph: arguments are the symbol, then the graph
  and its reference arclength derivative (**not** divided by the
  squared radius — that conversion is included here). -/
  meter : (MovingLoop.Off → 𝓡) → Echo → Echo → Echo
  /-- Skin version (no extra labels). -/
  indexHat : (MovingLoop.Off → 𝓡) → Skin → Skin → Skin

export Meter (meter indexHat)

def aim [MovingLoop] (p : 𝓡 × 𝓡) (y z : 𝓡) : MovingLoop.Off :=
  (p, y / MovingLoop.r p ^ 2, z / MovingLoop.r p ^ 2)

/-!
## Charging solver: output data and analytic dependence

Paper II A4+A6. Given an input `Load` and a *trial* inner velocity,
we produce the film variables, including an `Offer` for updating the
velocity by the elliptic operator. `perform` uses the fixed point in
inner velocity as well.
-/

/-- Trial velocity at inner bank, given by `(C,G)`. -/
abbrev Trace := Skin × Skin

/-- Charging and quiet film variables on a strip. See sections
A4.4, A4.6. Momentum `u` is written p in those sections.
Coefficients include the stress term. -/
structure Reel where
  co : Coeff
  note : Note
  /-- Area offset of graph. -/
  y : Echo
  /-- Arclength derivative along graph of `y` (reference arclength). -/
  z : Echo
  /-- Flux G. -/
  g : Echo
  /-- Potential: through-primitive with arclength derivative C minus
  inner value of C. -/
  psi : Echo
  /-- Correction C: u + C gives covariant tangential induced velocity. -/
  c : Echo

def Reel.flux (d : Reel) := d.co.flux d.note.u
def Reel.v (d : Reel) := d.co.vel d.note.u

structure Log where
  offer : Offer
  /-- Inner metric, relative to reference arclength. -/
  tape : Skin
  /-- Quiet length calibration. -/
  cal : 𝓡
  /-- Outer momentum. -/
  j : Skin
  /-- Its arclength primitive. -/
  phi : Skin
  reel : Stack Reel

class Engine where
  showing : Load → Trace → Log
  bank : Load → Trace

export Engine (showing bank)

structure Reel.Disc (f : 𝓡 → Reel) : Prop where
  co : AnalyticDisc.Disc (fun z => (f z).co)
  note : Note.Disc (fun z => (f z).note)
  y : AnalyticDisc.Disc (fun z => (f z).y)
  z : AnalyticDisc.Disc (fun z => (f z).z)
  g : AnalyticDisc.Disc (fun z => (f z).g)
  psi : AnalyticDisc.Disc (fun z => (f z).psi)
  c : AnalyticDisc.Disc (fun z => (f z).c)

structure Log.Disc (f : 𝓡 → Log) : Prop where
  offer : AnalyticDisc.Disc (fun z => (f z).offer)
  tape : AnalyticDisc.Disc (fun z => (f z).tape)
  cal : AnalyticDisc.Disc (fun z => (f z).cal)
  j : AnalyticDisc.Disc (fun z => (f z).j)
  phi : AnalyticDisc.Disc (fun z => (f z).phi)
  reel (b s) : Reel.Disc (fun z => (f z).reel b s)

variable [Engine] [MovingLoop] [Protocol]

def perform (l : Load) : Log := showing l (bank l)

/-- Allowed inner-bank velocity trials. -/
structure Trial (slow : Bool) (t : Trace) : Prop where
  tan : Clean slow t.1
  flux : Clean slow t.2
  small : BankJump.InnerSmall t (scalePowerNorm (-0.85))

/-- Through-film solution at an admissible input and trial. -/
structure Lit (slow red : Bool) (l : Load) (t : Trace) (d : Log) : Prop where
  valid : Valid slow red l
  trial : Trial slow t
  eq : d = showing l t

variable [BankJump]

/-- Changing only reserves or later blocks, for a common trial inner trace:
prefix exact; change of totals charged only to tails. -/
structure Shared (d d' : Log) (M : ℝ) : Prop where
  front : SameFront d.reel d'.reel
  yi : d.offer.1.1 = d'.offer.1.1
  width : ∀ p ∈ skin.dom, ‖d.offer.1.2 p - d'.offer.1.2 p‖ ≤ MovingLoop.weight p * M
  jump : BankJump.JumpSmall (d.offer.2 - d'.offer.2) M

class EngineLaw : Prop where
  offer_valid {s r l t d} : Lit s r l t d → BankJump.Valid s d.offer
  perform_lit {s r l} : Valid s r l → Lit s r l (bank l) (perform l)
  fixed {s r l} : Valid s r l → bank l = BankJump.respond (perform l).offer
  showing_disc {s r} {l : 𝓡 → Load} {t : 𝓡 → Trace} : Disc l → Disc t →
    (∀ z, ‖z‖ < 1 → Valid s r (l z)) → (∀ z, ‖z‖ < 1 → Trial s (t z)) →
    Log.Disc (fun z => showing (l z) (t z))
  bank_disc {s r} {l : 𝓡 → Load} : Disc l → (∀ z, ‖z‖ < 1 → Valid s r (l z)) →
    Disc (fun z => bank (l z))
  shared {s r l l' t d d'} : Lit s r l t d → Lit s r l' t d' →
    l.1 = l'.1 → SameFront l.2 l'.2 → Shared d d' (scalePowerNorm 0.005 * purse r)
  /-- Nearby even after the bank fixed point, in units of the trial ball. -/
  bank_compare {s r l l'} : Valid s r l → Valid s r l' →
    l.1 = l'.1 → SameFront l.2 l'.2 →
    ∃ (p : 𝓡 → Trace) (x : 𝓡), Disc p ∧ (∀ z, ‖z‖ < 1 → Trial s (p z)) ∧
      p 0 = bank l ∧ p x = bank l' ∧ ‖x‖ ≤ scalePowerNorm 0.87 * purse r

export EngineLaw (perform_lit showing_disc bank_disc bank_compare)

namespace Lit
export EngineLaw (offer_valid shared)
end Lit

theorem perform_disc [EngineLaw] {s r} {l : 𝓡 → Load} (dl : Disc l)
    (vl : ∀ z, ‖z‖ < 1 → Valid s r (l z)) :
    Log.Disc (fun z => perform (l z)) :=
  showing_disc dl (bank_disc dl vl) vl fun z h => (perform_lit (vl z h)).trial

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Fit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Grid.GapArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WBaseSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Chart

/-!
# Station core wave inputs

Reflecting proof, especially ADS Q–I. Here we operate with the actual packets,
i.e. with occupation weights already included, prior to the additional overall
physical amplitude factor.

* `Boat`: inputs to the PDE-based wave operator (packet bank, geometry, detuning).
* `Boat.wave`: oscillator amplitudes at a point of phase space (phase-torus
  argument), assembled from the packets.
* Infinitesimal actions and kinetic operator.

Conventions:

* Positive temporal frequency, with spacetime oscillation of sign
  `exp(−i E t)`. Fourier characters of the phase torus with sign
  `exp(+i θ·w)`.
* If a packet bank x is installed with weights `sqrt(u)` as in
  `Grid.wave`, a *gradient* is installed as oscillator with weights
  `1 / sqrt(u)` (equivalently, divide it first by u).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

namespace Bank

/-- Twice-real pairing; duality between gradient variables and packet
variables. No additional population factors. -/
def pair (X Y : Bank) : K :=
  ∫ᶻ i, (∫ᶻ w, 2 * (Pack.kip2 (X i w) (Y i w)).re ∂gridZ) ∂siteZ

def act (r : KS3) (φ : Phase) (X : Bank) : Bank :=
  fun i w => KC.phase (φ i ⬝ᵥ w) • Pack.rspin r (X i w)

def phase (φ : Phase) (X : Bank) : Bank :=
  fun i w => KC.phase (φ i ⬝ᵥ w) • X i w

/-- Infinitesimal retardation in cylinder time. -/
def rTime (g : Grid) (X : Bank) : Bank :=
  fun i => (g.u i)⁻¹ • Sheaf.rTime (g.u i) (X i)

def rTurn (a : Fin 3 → K) (X : Bank) : Bank :=
  fun i => Sheaf.rTurn a (X i)

def rPhase (φ : Phase) (X : Bank) : Bank :=
  fun i => Sheaf.rPhase (φ i) (X i)

end Bank

/-- Installation (positive wave). -/
def Grid.wave (g : Grid) (X : Bank) (θ : Phase) : Pack.WallOsc :=
  fun z =>
    ∫ᶻ i, K.sqrt (g.u i) •
      (∫ᶻ w, KC.phase (θ i ⬝ᵥ w) * Pack.inst (g.q i) (g.u i) (X i w) z ∂gridZ)
    ∂siteZ

def Grid.divU (g : Grid) (X : Bank) : Bank :=
  fun i => (g.u i)⁻¹ • X i

@[ext (iff := false)]
structure Boat where
  grid : Grid
  /-- Detuning in half-cycle convention (before overall scaling). -/
  speed : Speed
  /-- Packet bank (not satellite-divided). -/
  x : Bank

namespace Boat

instance : Inhabited Boat := ⟨⟨default, 0, 0⟩⟩

/-- Scale conditions for the packet-model approximation. -/
def Cabin (v : Boat) : Prop :=
  Price (0.98 * Vv) v.grid.u ∧ Price (-2 * Jj) v.x ∧ Price (-2 * Jj) v.speed.d0

def wave (v : Boat) : Phase → Pack.WallOsc :=
  v.grid.wave v.x

structure Joint {X R : Type} [Reps X R] (V : X → Boat) (U : Set X) : Prop where
  grid : Grid.Joint (fun t => (V t).grid) U
  speed : LiftsOn (fun t => (V t).speed) U
  x : Bank.Joint (fun t => (V t).x) U

structure Move (V : K → Boat) : Prop where
  grid : Grid.GapArc (fun t => (V t).grid)
  speed : Arc (fun t => (V t).speed)
  x : Arc (fun t => (V t).x)

structure Near (v v' : Boat) (p : ℝ) : Prop where
  q : Price p (v.grid.q - v'.grid.q)
  u : Price p (v.grid.u - v'.grid.u)
  speed : Price p (v.speed - v'.speed)
  x : Price p (v.x - v'.x)

/-- Kinetic operator in wave-gradient variables (time term with compact
energy, not yet expanded to leading cell energy). -/
def kg (v : Boat) : Bank :=
  fun i w =>
    (-v.speed.d0) • Pack.rEnergy (v.grid.u i) (v.x i w) -
      v.grid.u i • Pack.rang v.speed.Ω (v.x i w) -
      (v.grid.u i * (w ⬝ᵥ v.speed.ν i)) • v.x i w

end Boat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

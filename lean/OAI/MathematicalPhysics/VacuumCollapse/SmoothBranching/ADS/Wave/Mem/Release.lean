module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Chant

/-!
# Release from profile coordinates

Reflecting proof, KT system.

A zero of the cell equations in chart coordinates is an exact solution
of the packet equations with pin columns. With the columns turned off,
inversion for the KT system follows from inversion for the equations
in chart coordinates and the additional mixed-row inversion. This file
sets out these transfer principles.

* `Seat.Ember`: packet properties at a solution in chart coordinates.
* `Seat.Trill`: comparison of a KT-system solution with a response
  in chart coordinates.
* `ReleaseTheory`: transfer theorems, including in liftable families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open Pack

namespace Seat

variable (s : Seat)

def ember (primary : Bool) (z : Vars) : Stem :=
  s.form primary 0 (s.atZ z)

/-- Gradient column coefficients. -/
def heat (z : Vars) : GeoVec :=
  s.knobs (s.atZ z)

def gain (z : Vars) (i : Clr) : K :=
  waveMass (s.pack (s.atZ z) i)

/-- Physical variation from chart variation. -/
def whiff (z : Vars) : K × Vars → Bud :=
  difZ (fun p => s.bud p.1 (s.atZ p.2)) (0,z)

variable [Through]
variable (primary : Bool) (r sat p : ℝ) (z : Vars)

local notation "x" => s.ember primary z

structure Ember : Prop where
  ready : (x).Ready primary r
  ears : (x).ears = s.base.energy
  mass : (x).σ = ∑ i ∈ Finset.univ.erase (0 : Clr), s.base.energy i
  G : (x).G + (x).cols { (0 : Aux) with geo := s.heat z } = 0
  b : (x).b = if primary then s.base.b else (x).readB
  heat (i) : s.heat z i = (s.gain z i / s.ell) • z.geo i
  gain (i) : s.gain z i = waveMass ((x).wave i)
  gain_approx (i) : High 0 (s.gain z i - s.base.energy i)
  idle {i} : ¬s.Pin i → s.heat z i = 0
  ordinary : primary = false →
    ∀ i, s.heat z i 0 = 0 ∧ s.heat z i 1 = 0
  silent : s.heat z = 0 ↔ z.geo = 0

/-- Comparison at a KT response, up to phase. -/
structure Trill (a : Aux) (y : Vars) : Prop where
  nu : a.y.nu = (s.ell^2)⁻¹ • y.nu
  geo (i) : a.geo i = (s.gain z i / s.ell) • y.geo i
  phase : a.phase = 0
  X : ∃ α, a.y.X = (s.whiff z (a.y.lam,y)).X + (x).X.rPhase α
  ρ : (x).dρ a.y = (x).dρ (s.whiff z (a.y.lam,y))

/-- Small variations through the chart. -/
structure Flicker (lam : K) (y : Vars) : Prop where
  fits : (s.whiff z (lam,y)).Fits (x).can false p
  occ : (s.whiff z (lam,y)).lam = lam
  path (a : K) : Price 1000 (a • (lam,y)) →
    let η (t : K) := s.bud (t*a*lam) (s.atZ (z + (t*a) • y))
    HasDifZ η 0 1 (a • s.whiff z (lam,y)) ∧
    Arc η ∧
    (∀ t ∈ delta, (η t).Fits (x).can false p) ∧
    (∀ t ∈ delta, Price (-(c 27 : ℝ)) (η t))

/-- KT inputs without activation, phase, pin or angular-velocity request;
packet forcing pure and phase compatible. -/
structure Hum (h : Aux) : Prop where
  fits : h.Fits (x).can false p
  lam : h.y.lam = 0
  w : h.y.w = 0
  nu {i} : ¬s.Active i → h.y.nu i = 0
  geo : h.geo = 0
  phase : h.phase = 0
  pure {w} : h.y.X w ≠ 0 → s.board.Pure w
  tap (i) : phaseTap 0 h.y.X (x).X i = 0

/-- KT response comparison. -/
structure Playbook : Prop where
  perfect : (x).Perfect primary r
  hum {p : ℝ} : r ≤ p → p ≤ auxTop →
    ∀ {h}, s.Hum primary p z h →
      let input := s.coded z h.y.nu ((x).blow h)
      let y := s.answer r sat z false input
      (s.venue r sat p).Fit input ∧
      (s.venue r sat p).Fit y ∧
      s.Trill primary z ((x).back primary false h) y
  dose : primary = false → s.Active 0 →
    s.Trill primary z (x).dose
      (s.answer r sat z false (-s.fuel false z))

end Seat

variable [Through]

namespace Seat

variable {P R : Type} [Reps P R] (U : Set P)
variable (s : P → Seat) (primary : Bool) (r sat : P → ℝ) (z : P → Vars)

local notation "ve" t:arg => venue (s t) (r t) (sat t) auxTop
local notation "em" t:arg => ember (s t) primary (z t)

/-- Liftable dependence in chart and mixed inversions. -/
structure Chorus : Prop where
  answer {b : P → Vars} {q} :
    (∀ t ∈ U, (ve t).Fit (b t)) →
    Vars.Joint b U → (∀ t ∈ U, Price q (b t)) →
    ∀ {lock}, lock ≤ !primary →
      Vars.Joint (fun t => (s t).answer (r t) (sat t) (z t) lock (b t)) U
  half {b : P → Sheaf} {q} :
    (∀ t ∈ U, Sheaf.Fits (em t).can primary auxTop (b t)) →
    (∀ t ∈ U, (em t).Mixed (b t)) →
    Sheaf.Joint b U → (∀ t ∈ U, Price q (b t)) →
    Sheaf.Joint (fun t => (em t).halfBack primary (b t)) U

end Seat

class ReleaseTheory : Prop where
  ember {s : Seat} {primary r sat z} :
    s.Hot primary r sat z → s.Ember primary r z
  flicker {s : Seat} {primary r sat z p} :
    s.Hot primary r sat z → r ≤ p → p ≤ auxTop →
    ∀ {lam y}, (s.venue r sat p).Fit y → (lam ≠ 0 → s.Active 0 ∧ sat ≤ p) →
      s.Flicker primary p z lam y
  playbook {s : Seat} {primary r sat z} :
    s.Dial primary r sat z → (s.ember primary z).Half primary r →
    s.Playbook primary r sat z
  joint {P R : Type} [Reps P R] {U : Set P} {s : P → Seat} {primary}
    {r sat : P → ℝ} {z : P → Vars} :
    (∀ t ∈ U, (s t).Dial primary (r t) (sat t) (z t)) →
    (∀ t ∈ U, ((s t).ember primary (z t)).Half primary (r t)) →
    Seat.Joint s U → Vars.Joint z U → Seat.Chorus U s primary r sat z →
    ∀ {b : P → Aux} {q},
      (∀ t ∈ U, (b t).Fits ((s t).ember primary (z t)).can primary auxTop) →
      Aux.Joint b U → (∀ t ∈ U, Price q (b t)) →
      ∀ {lock}, lock ≤ !primary →
        Aux.Joint (fun t => ((s t).ember primary (z t)).back primary lock (b t)) U

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

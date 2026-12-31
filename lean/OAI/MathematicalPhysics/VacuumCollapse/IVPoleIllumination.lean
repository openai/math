module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Illumination
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Spectral dossier for surgery

The reverse laser produces a continuous family over matrix gains. There is
a continuous obstruction matrix `G` (a normalized bordered response) in
a full metric neighborhood. Vanishing obstruction forces a semisimple
pole of the desired multiplicity. Moreover, on the gain disk itself we
will have illuminated modes.

Here we record data for use at successful points; only `G` and the
metric itself need continuity. In particular, damping settings,
mode bases and actuators can be selected afresh each time.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

section
open Stabilization.Branching

open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl Filter
open scoped Topology SmoothBranching.FastInstances

namespace Stabilization.West

open SmoothBranching.Stab.Pole (sun)

local notation "U" => Ground (Ten ℝ)

/-- Successful spectral station at a zero of `G`. -/
structure Witness (d : ℕ) where
  γ : ℕ
  setup : Setup
  u : U
  R : Reader d

/-- Rate before the shift by -2. -/
def cut : ℝ := 1.95

variable {d : ℕ}

abbrev Witness.x (w : Witness d) (P : ℝ) : Return SymIx :=
  ret w.γ P cut w.setup w.u

structure Witness.Perfect (θ : Turf) (P : ℝ) (g : Fabric)
    (w : Witness d) : Prop extends Stable θ w.γ P 600000 w.setup w.u where
  ready_all : Ready w.γ Set.univ w.u
  gauge : w.setup.shrink.C w.u = 0
  same (z) : sp z ∈ ki → gi g z = Reduced.decode (w.u.uncurry z)
  gap : (w.x P).gap
  reads : (w.x P).Reads w.R
  action (v) : (w.x P).action w.R v = sun P • v

/-- Basis and actuator data. Used on the original disk only. -/
structure Beam (d : ℕ) extends Witness d where
  actuator : V d →ₗ[ℝ] U

def Beam.incoming (b : Beam d) (P : ℝ) (i : Fin d) : U :=
  (b.x P).mode b.R (Pi.single i 1)

structure Beam.Valid (θ : Turf) (P : ℝ) (g : Fabric)
    (b : Beam d) : Prop extends Witness.Perfect θ P g b.toWitness where
  profile (v) : Profile ⊤ (b.actuator v)
  twist : (b.x P).twists (fun v => sun P • v) b.actuator
  control (h) : ((b.x P).X 32).mem h →
    ∃ v c, ((b.x P).X 32).mem v ∧
      sun P • v - (b.x P).A v - (b.x P).kick (b.actuator c) = h

end Stabilization.West

namespace SmoothBranching.Stab.Pole
open Stabilization.Branching.Stab

open Stabilization

structure Dossier (d : ℕ) where
  p : ℕ
  shell : Mat d → Cal.Shell
  G : Fabric → Mat d

variable {d : ℕ}

def disk : Set (Mat d) := Metric.closedBall 0 1

namespace Dossier

abbrev P (D : Dossier d) := shift D.p
abbrev g (D : Dossier d) (x : Mat d) := (D.shell x).g

/-- Gauge for continuity along the original disk. -/
abbrev fine (D : Dossier d) (θ : Turf) : Gauge Fabric :=
  Cyc.gauge D.p (98 * θ.S / 100)

/-- For `G` and nearby successful points. -/
abbrev coarse (D : Dossier d) (θ : Turf) : Gauge Fabric :=
  Cyc.gauge D.p (90 * θ.S / 100)

structure Point (θ : Turf) (D : Dossier d) (x : Mat d) : Prop where
  period : (D.shell x).p = D.p
  reg : (D.fine θ).mem (D.g x)
  continuous : Tendsto D.g (𝓝[disk] x) ((D.fine θ).around (D.g x))
  close : ‖D.G (D.g x) - x‖ ≤ 1/2
  near : ∀ᶠ g in (D.coarse θ).around (D.g x),
    Tendsto D.G ((D.coarse θ).around g) (𝓝 (D.G g)) ∧
      (D.G g = 0 → ∃ w : West.Witness d, w.Perfect θ D.P g)

structure Valid (θ : Turf) (D : Dossier d) : Prop where
  one : 1 ≤ D.P
  point (x) : x ∈ disk → D.Point θ x

end Dossier

end SmoothBranching.Stab.Pole

end

/-!
## Illuminated dossiers

At every zero on the gain disk itself, we can arrange not just a perfect
pole, but actuators seeing its full cokernel and the joint illumination
test. This uses shrinking modes and arbitrary sufficiently regular
adjoint testers. They'll be instantiated by expansion-side transfer.
-/

open Stabilization.Branching

open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Set

variable {d : ℕ}

namespace Stabilization.West.Beam

open SmoothBranching.Stab Stabilization.Branching.Stab
open SmoothBranching.Stab.Pole (sun)

local notation "U" => Ground (Ten ℝ)

structure Tester (b : Beam d) (P : ℝ) (w : Fin d → U) : Prop where
  cd (i) : (w i).Class 2 univ
  per (i) : (w i).Per univ
  twist (i t) : w i (t + P) = (sun P)⁻¹ • w i t
  response {h f : U} {c}
    (hc : h.Class 2 univ) (hp : h.Per univ) (ht : ∀ t, h (t+P) = sun P • h t)
    (fc : f.Class 0 univ) (fp : f.Per univ)
    (eq : ∀ t, EqOn ((b.x P).m.raw h t) ((f + b.actuator c) t) ki) (i) :
    brickPair 0 P (w i) f = c i

structure Lights (b : Beam d) (φ : Cal.Farm) (s : Cal.Shell) (P : ℝ) : Prop where
  inside : ∀ z ∈ b.setup.locus, s.sheet.gap z < 0
  lit (w) : b.Tester P w → Pigment.Lit φ s b.u (b.incoming P) w

end Stabilization.West.Beam

namespace SmoothBranching.Stab.Pole
open Stabilization.Branching.Stab

def Dossier.Lit (D : Dossier d) (φ : Cal.Farm) : Prop :=
  ∀ x ∈ disk, D.G (D.g x) = 0 →
    ∃ b : Stabilization.West.Beam d, b.Valid φ.θ D.P (D.g x) ∧ b.Lights φ (D.shell x) D.P

end SmoothBranching.Stab.Pole

end
end

end OAI.MathematicalPhysics.VacuumCollapse

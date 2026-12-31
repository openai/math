module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PoleWeather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.IVPoleKite
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.IVPoleIllumination
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# What we ask of the passive probes

The stamp records the results needed at *one point* on the disk of
**exact, post-laser** stations in the shrinking chamber. We phrase the
conclusions purely in terms of plays (with twist and forcing) at the take
itself. They'll survive passage to ordinary metric modes.

* Away from the target sun, full exclusion.
* Near the sun, the bordered test: actuators can control the seam; and
  every sensor reading is achieved with indicated approximate coefficients.
* The illumination test. This is conditional: intended at a successful
  zero of the eventual obstruction matrix, with the sensor columns then
  giving actual kernel modes, and against every tester representing
  cokernel responses. But here, we don't even ask for the latter facts;
  we just use any modes and testers compatible with the experiments.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open Stabilization.Branching.Cal SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Set

local notation "U" => Ground (Ten ℝ)

variable [Tracks] {θ : Turf} {d : ℕ}

/-- Sensor-normalized twisted response for one column. -/
def Read (τ : Take θ) (a : Emitter d) (b : Receiver d)
    (z : ℂ) (i : Fin d) (c : Cx (V d)) (s : Cx (Song θ)) : Prop :=
  τ.Fly z (a.send τ.P z c) s ∧ ∀ w, b.read (s w).u = Pi.single i w.re

/-- Tester against all playable sources, with minus-sign convention
(`+ send c` added to make the source solvable, read off `c`). -/
structure Tested (τ : Take θ) (a : Emitter d) (w : Fin d → U) : Prop where
  profile (i) : Profile 2 (w i)
  twist (i t) : w i (t + τ.P) = (sun τ.P)⁻¹ • w i t
  reply {f : Cx U} {c : Cx (V d)} {s : Cx (Song θ)} (hf : Profile 0 (f 1))
    (h : τ.Kite (sun τ.P) (f + a.send τ.P (sun τ.P) c) s) (i) :
    Stabilization.brickPair 0 τ.P (w i) (f 1) = c 1 i

def Glow (φ : Farm) (shell : Shell) (τ : Take θ)
    (a : Emitter d) (b : Receiver d) : Prop :=
  ∀ (u : U) (v w : Fin d → U),
    (∀ t, EqOn (u t) (τ.u t) ki) →
    (∀ i c s, Read τ a b (sun τ.P) i c s → ∀ t, EqOn (v i t) ((s 1).u t) ki) →
    Tested τ a w →
    Pigment.Lit φ shell u v w

open scoped Cx

structure Stamp (φ : Farm) (shell : Shell) (τ : Take θ)
    (a : Emitter d) (b : Receiver d) (x : Mat d) : Prop where
  shade : τ.Shade d
  send : a.Good
  recv : b.Good
  border (z) (hz : Window τ.P z) : τ.Border z a
  read (z) (hz : Window τ.P z) (i) :
    ∃ c s, Read τ a b z i c s ∧ ‖c - ideal τ.P a.eps z x i‖ ≤ a.eps / 4
  glow : Glow φ shell τ a b

end

/-!
## Assembling the spectral dossier

The input is a stamped family of actual calibrated stations. Here we
don't have to track the base, WKB estimates or any other infinitesimal
data.
-/

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open Stabilization.Branching.Cal Cyl Filter
open scoped Topology

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks]

structure Stamped (e : Env) (p : ℕ) (s : Mat e.n → Console e.θ) : Prop where
  period (x) (hx : x ∈ disk) : (s x).site.p = p
  setup (x) (hx : x ∈ disk) : (s x).setup = (s 0).setup
  fitted (x) (hx : x ∈ disk) : Fitted e true (s x)
  continuous (x) (hx : x ∈ disk) : Tendsto (fun y => (s y).site.g) (𝓝[disk] x)
    ((Cyc.gauge p (98 * e.θ.S / 100)).around (s x).site.g)
  stamp : ∃ a b, ∀ x ∈ disk, Stamp e.farm (s x).site.shell (s x).toTake a b x

class StampAPI : Prop where
  assemble {e : Env} {p : ℕ} {s} (h : Stamped e p s) :
    ∃ D : Dossier e.n,
      D.Valid e.θ ∧ D.Lit e.farm ∧ ∀ x, D.shell x = (s x).site.shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

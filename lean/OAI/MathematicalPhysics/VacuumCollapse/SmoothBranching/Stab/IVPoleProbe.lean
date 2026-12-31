module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Light
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout.IVPoleClearance
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

open Stabilization

/-!
# Passive probes through the controller

After designing and placing the lasers, test them at any twist in the
bordered part of the spectral contour. No regular selection of solutions
is needed. There are two tests:

* Prescribe a unit reading at one sensor, using the mixed aperture
  derivative (still before truncating any past integrals). Here we
  simultaneously get the actuator obstruction and all passive window
  readings.
* Instead, send through a passive window by a packet representing a
  mixed aperture derivative. Here we get the actuator obstruction.

The specified accuracy is fixed, not infinitesimal. This makes it possible
to design first with relays, and control the errors from the polar
realization of the design and from self interaction. Nevertheless the
sensor normalization in the first test is exact.

Like `DeskAPI` the output uses the base shrinking station, before the
laser deformation. See also Hp1.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
namespace Pole.Probe
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology ContDiff FastInstances Cx

local notation "G" => Ground (Ten ℝ)

/-- Error tolerance as fraction of obstruction scale. -/
def error (d : ℕ) (eps : ℝ) := eps / (10000 * ((d:ℝ)+1)^4)

/-- Pack a single probe into an emitter for the twisting convention. -/
def single (P T : ℝ) (F : G) : Emitter 1 where
  emit _ := F
  eps := 10^(-6 : ℤ)
  width := P + T + 1

def prompt (P T : ℝ) (F : G) (z : ℂ) : Cx G :=
  (single P T F).send P z (Cx.single (fun _ => 1))

variable [Base] [Layout] (e : Cal.Env)

local notation "s" => Base.show0 e

structure Config where
  mold : Wedge.Mold
  δ : Hy ℝ
  r : Hy ℝ
  dev : Fin (Base.count e) → Hy Device
  settings : Settings e mold pulse δ r dev
  R : ℝ
  large : Base.radius e ≤ R
  pot : Hy (Pot e.n)
  z : Hy ℂ
  pin : Ev ((s).Pinning R pot z true)

abbrev center (i : Passive e.n) : Sky := (Layout.extra e i).spot (s).site.i 0

def reading (i : Passive e.n) (a : Song e.θ) : ℝ :=
  Base.readScale e i * fixedTest (s).site.shell (Layout.extra e i) ((s).portRead a)

/-- On a passive window, the macro reading and all its derivatives are
bounded, with no subpower loss. -/
structure Listens (i : Passive e.n) (a : Hy (Cx (Song e.θ))) : Prop where
  reads (x : Hy Sky) (hx : Near (𝓝 (center e i)) x) :
    Ev (∀ w, Sky.Reads (s).site.i (fun t => ((s).slots t).frame)
      ((s).portVary (a w)) x ((s).portRead (a w) x))
  cd (x : Hy Sky) (hx : Near (𝓝 (center e i)) x) :
    Ev (∀ w, ContDiffAt ℝ ∞ ((s).portRead (a w)) x)
  jet (x : Hy Sky) (hx : Near (𝓝 (center e i)) x) (w : Hy ℂ) (hw : ‖w‖ ≲ 1) :
    AllJetAt .base 1 ((s).portRead (a w)) x

variable {e} [Lamp] [Tracks]
local notation "α" => error e.n (Emitter.eps (Lamp.source e))

def Config.plays (b : Config e) (F : Hy (Cx G)) (a : Hy (Cx (Song e.θ))) : Prop :=
  ∃ p Z, (socket e b.mold pulse 1).Broadcast s b.δ b.r b.dev b.z
    (fun i => Base.level e i b.pot) F (fun _ _ _ => 0) a p Z

/-- Output for a sensor test. -/
structure Sounded (b : Config e) (i : Fin e.n) (c : Hy (Cx (V e.n)))
    (a : Hy (Cx (Song e.θ))) : Prop where
  bound : ‖c‖ ≲ 1
  actuator : Ev (‖c - ideal (s).P (Lamp.source e).eps b.z b.pot.2 i‖ ≤ α)
  plays : b.plays ((Lamp.source e).send (s).P b.z c) a
  listens_sensor (k : Fin e.n) : Listens e (.sensor k) a
  norm_sensor (k : Fin e.n) :
    Ev (∀ w : ℂ, reading e (.sensor k) (a w) = if k = i then w.re else 0)
  listens_win (p : Fin e.n × Fin e.n) : Listens e (.win p) a
  win (p : Fin e.n × Fin e.n) :
    Ev (|reading e (.win p) (a 1) - (if p.1 = i then 1 else 0)| ≤ α)

/-- Output for a window test with coefficient t. -/
structure Reply (b : Config e) (j : Fin e.n) (T : ℝ) (t : Hy ℝ) (F : Hy G)
    (c : Hy (Cx (V e.n))) (a : Hy (Cx (Song e.θ))) : Prop where
  bound : ‖c‖ ≲ 1
  actuator : Ev (‖c - Cx.single (Pi.single j t)‖ ≤ α)
  plays : b.plays (prompt (s).P T F b.z + (Lamp.source e).send (s).P b.z c) a
  fueled : Emitter.Fueled e (single (s).P T F)

class API [Plan] [Fill.Rim] [Requested] : Prop where
  sound {e : Cal.Env} (he : Requested.valid e) (b : Config e) (i : Fin e.n) :
    ∃ c a, Sounded b i c a
  send {e : Cal.Env} (he : Requested.valid e) (b : Config e)
    {p : Fin e.n × Fin e.n} {T : ℝ} (dur : T = Layout.duration e (.win p))
    {t : Hy ℝ} (ht : Ev (|t| ≤ 2)) {F : Hy G}
    (pack : Pigment.Packet pulse (Base.show0 e) (Layout.extra e (.win p)) T
      (Base.sendScale e (.win p) * t) F) :
    ∃ c a, Reply b p.2 T t F c a

end Pole.Probe
end

namespace Laser.Ray.Layout
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray.Layout
open SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control
open scoped Topology FastInstances

variable [Base] [Layout] [Plan] [Fill.Rim] {e : Cal.Env} {i : Pole.Passive e.n} {T : ℝ}

lemma Clearance.on_track (h : Clearance e i T)
    {x} (hx : x ∈ Pigment.track (Base.show0 e).site.i (spot e i) T) :
    ∀ᶠ y in 𝓝 x, OpenSeat e y := by
  obtain ⟨d, hd, rfl⟩ := hx
  exact h.seat _ (by gcongr; exact hd.2)

lemma Clearance.cruise (h : Clearance e i T) :
    Pigment.Cruise (Base.show0 e) (spot e i) T where
  pos := h.pos
  lives := h.lives _ le_rfl
  path hx := (h.on_track hx).mono fun _ s =>
    ⟨s.radius.trans (by norm_num), s.good, s.decode, s.smooth⟩
  ne := h.ne
  punctured hx := (h.on_track hx).self_of_nhds.red
  outside := h.exit

end Laser.Ray.Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

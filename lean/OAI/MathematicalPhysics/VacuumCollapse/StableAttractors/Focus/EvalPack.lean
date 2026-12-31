module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Logbook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Play
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCyc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Scroll
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Diagonal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Ports for the focused construction

The finite-memory terms in [V] K1,K2,K7,K8. This file
defines the port plots, formal coefficients, actual ports, and
receipt describing a suitable series of port coefficients.

Coordinate conventions:

* Aligned: working in moving coordinates defined by frame slots.
  Use aligned inputs to plot the readings. At frequency k, the monitor
  data correspond to aligned metric
  `metric(x) + k⁻¹ amp(x, k phase(x))`, but the plotted readings first
  take *circle means* before applying sensor functionals.
* Lab: channels operate here; in particular we push to lab to use the
  sensors, not changing variables under the sensor integrals. The
  targets are lab fields; after inserting them into the plotted
  settings, pull back to aligned to complete the port plot.

See `CodesAPI`, `PortsAPI` for properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Veil
open Source (Config Slots)
open Set
open scoped Accelerate FastAdditive

variable {c : Config}

/-! ## Port plot interfaces -/

/-- A point of a plot of slow metric, slots, amplitude and phase.
Fields metric through phase are aligned, and only used to form
the readings on the sensor patch. -/
structure Monitor (c : Config) where
  slots : ℝ → Slots c
  metric : TenF
  amp : Pt × ℝ → Ten ℝ
  phase : ScalF

def Scroll.eval (b : Scroll c) (e : ℝ × ℝ) : Monitor c where
  slots := b.slots.eval e
  metric := b.metric.eval e
  amp := fun z i => Sheet.eval e z.2 (b.amp i) z.1
  phase := b.phase.eval e

namespace Target

/-- Insert the settings target, *after* all readings. Lab coordinates. -/
def bias (r : Target) (d : ℝ) (f : Frozen) : Frozen where
  a := f.a - d • r.frozen.a
  lam := f.lam - d • r.frozen.lam
  f := f.f - d • r.frozen.f

/-- After settings are frozen at `f`, insert target and pull back. -/
def pack (r : Target) (d : ℝ) (φ : VecF) (f : Frozen) (x : Pt) : Ports ℝ :=
  Ports.mk ((pullFrozen φ (r.bias d f)).data x) (d • pullTen φ r.acc x)

end Target

namespace Monitor
variable (m : Monitor c)

def phi := Source.chart (fun t => (m.slots t).pose)
def psi := Source.unchart (fun t => (m.slots t).pose)

/-! ### Nonlinear reading map

We read at fixed lab points (avoids a change-of-variables formula).
Thus we push the input fields to the lab first.
-/

def g : TenF := pullTen m.psi m.metric

def u (θ : ℝ) : TenF := pullTen m.psi (fun x => m.amp (x, θ))
def angle := m.phase ∘ m.psi

/-- For actual δ = 1/k, at fast angle `θ` the metric is `g + δ u`.
Thus the constraint sensed
is `constraint δ` on the fast graph (holding gauge channels frozen at
the mean reading). There is *no* δ on the angular derivative. -/
def constraint (j : Job c) (δ : ℝ) (z : Pt × ℝ) : X 4 :=
  let h := m.g z.1 + δ • m.u z.2 z.1
  let p := grad4 m.g z.1 +
    (fun i => pd i m.angle z.1 • pd () (fun θ => m.u θ z.1) z.2) +
    δ • grad4 (m.u z.2) z.1
  Raw.C h (invTen h) p ((j.base.law.pre m.g).a z.1)

/-- Mean constraint. At δ=0 the remaining fast term averages to
zero; write the answer as the ordinary constraint plus the correction.
The latter vanishes at δ=0 even with no field hypotheses. -/
def signal (j : Job c) (δ : ℝ) : VecF :=
  j.base.law.C m.g + Cyc.mean (m.constraint j δ - m.constraint j 0)

/-- Freeze after reading metric and constraint in circle mean.
On metric channels use zero mean of u. -/
def frozen (j : Job c) (δ : ℝ) : Frozen :=
  let f := j.base.law.pre m.g
  { f with f := f.f - j.base.law.ic (m.signal j δ) }

def ports (j : Job c) (r : Target) (e : ℝ × ℝ) : Pt → Ports ℝ :=
  r.pack (e.1 ^ 4 * e.2) m.phi (m.frozen j (e.1 ^ 4))

end Monitor

namespace Scroll
variable (b : Scroll c)

/-- Frozen lab settings in the plotted reading (before target). -/
def frozen (j : Job c) (e : ℝ × ℝ) :=
  (b.eval e).frozen j (e.1 ^ 4)

/-- Port plot for a scroll. -/
def ports (j : Job c) (r : Target) (e : ℝ × ℝ) :=
  (b.eval e).ports j r e

open Classical in
/-- Formal coefficients of the ports. All ticks; truncate as needed.
In our application these are compatible with truncation and have the stronger property that
the amplitude and phase coefficients in the last four rows aren't used.

For convenience coefficients are consistent under truncation even outside
the tube of interest: there we use just constant-in-parameter settings. -/
def codes (j : Job c) (r : Target) : Codes := fun z x =>
  if x ∈ Cyl.tube 0.8 then
    plotCoeff z fun e => b.ports j r e x
  else
    if z = 0 then Ports.mk (j.base.ice.data x) 0 else 0

end Scroll

/-! ## Evaluation interfaces -/

namespace Ports

def input (p : Ports ℝ) (g : TenF) (x : Pt) : Inp ℝ :=
  Inp.mk (g x) (grad4 g x) (hes4 g x) (fun l => p (.setting l))

def drive (p : Ports ℝ) : Ten ℝ := fun l => p (.drive l)

end Ports

/-- What we need of a series `d` to be evaluated: `Book.OK`
(internally finite with parity), support depth and coefficient estimates, agreement
with exact `codes` on the arena at all standard ticks. -/
structure Receipt (j : Job c) (K : Scale) (r : ℋ Target)
    (s : ℋ (Scroll c)) (d : ℋ Codes) : Prop where
  ok : Ev (Book.OK d)
  depth (z : ℋ Tick) (_ : Ev (d z ≠ 0)) :
    K.Bd 0 (fun [Cur] => (z.n : ℝ))
  bound (z : ℋ Tick) (x : ℋ Pt) (_ : Ev (x ∈ j.arena)) :
    K.g.Sym ⊤ (d z) x 1 1
  match_std (z : Tick) :
    Ev (EqOn (d z) (s.codes j r z) j.arena)

namespace Mock

/-- Residual in aligned coordinates using the port series expansion. -/
def numerator (m : Mock c) (k : ℝ) (d : Codes) (y : ℝ) (x : Pt) : Ten ℝ :=
  let p := Book.eval (a k, y) d x
  driven (p.input (m.metric y) x) p.drive

/-- Actual ports after reading and introducing targets. -/
def ports (m : Mock c) (j : Job c) (k : ℝ) (r : Target) (y : ℝ) : Pt → Ports ℝ :=
  let p := m.play j k y
  r.pack (y * k⁻¹) p.phi p.frozen

end Mock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

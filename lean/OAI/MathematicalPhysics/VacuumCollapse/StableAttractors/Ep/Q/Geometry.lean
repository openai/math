module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Flare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto

/-!
# Real phase geometry of dark probes

The incoming horizontal Lagrangian from a detector is a graph along
the whole flight (`ProbeGeometry.flight`). Here are the more specific
real quadratic phase properties we use to transport symbols on this
flight.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Price

open PS Packet Fifth

namespace Route

variable (B : Route)

def point (w : ZY) : Z4 := (B.pt w, B.p w)

def Hess (t : ℝ) : Mat 3 := (B.S t).mm (B.R t).inv

/-- Phase in print spacetime variables as opposed to comoving. -/
def phi (x : X 4) : ℝ := B.Φ (B.here x)

def grad (w : ZY) : X 4 := X.cons (B.τ w) (B.p w)

/-- Contraction `H_ξξ : Hess`, producing the focusing term. -/
def trace (w : ZY) : ℝ :=
  ∑ i, ∑ j, pd (.inr i) (pd (.inr j) B.g.ham) (B.point w) * B.Hess w.1 i j

/-- Exact linear-quadratic identities at a time. -/
structure Ok (t : ℝ) : Prop where
  left (y : X 3) : B.label t (B.x (t, y)) = y
  right (x : X 3) : B.x (t, B.label t x) = x
  shift (y v : X 3) :
    B.label t (B.x (t, y) + v) = y + (B.R t).inv.mv v
  quad (y v : X 3) :
    B.Φ (t, y + (B.R t).inv.mv v) = B.Φ (t, y) + v ⬝ᵥ B.p (t, y) + B.χ t v
  grad (y : X 3) (i : Fin 4) : pd i B.phi (B.pt (t, y)) = B.grad (t, y) i
  dot (y : X 3) : pd 0 (fun x => (B.here x).2) (B.pt (t, y)) =
    -((B.R t).inv.mv (B.dx (t, y)))
  chi_const : B.χ t 0 = 0
  chi_grad (i : Fin 3) : pd i (B.χ t) 0 = 0
  chi_hess (i j : Fin 3) : pd i (pd j (B.χ t)) 0 = B.Hess t i j
  jac_ne : B.jacAmp t ≠ 0

end Route

variable [Epoch]

/-- Harmless exponent for geometric losses. -/
@[price_unfold] def slack : ℝ := 0.0001*q

/-- Times inside the probe window with margin. -/
def Safe (P : Probe) (t : ℋ ℝ) : Prop :=
  ∀ u : ℋ ℝ, K.Bd (-0.03*q) (u - t) →
    Ev (u ∈ interior (probeWindow P))

/-- Running frequency exponent via time. -/
structure Level (t : ℋ ℝ) (ℓ : ℝ) : Prop where
  lower : q - j ≤ ℓ
  upper : ℓ ≤ q
  exp : K.Mag ((s - 1/2) * (q - ℓ)) (Real.exp t)

/-- Tube in comoving coordinates. -/
def InTube (P : Probe) (w : ℋ ZY) : Prop :=
  Safe P w.1 ∧ K.Bd (-0.41*q) w.2

namespace Route

/-- Estimates along a flight. -/
structure Regular (B : ℋ Route) (t : ℋ ℝ) : Prop where
  time : K.Bd 0 t
  ok : Ev (B.Ok t)
  centerX : K.Sym slack 0 (fun t => (B.center t).1) t
  centerP : K.Sym slack q (fun t => (B.center t).2) t
  pos : K.Sym slack slack B.R t
  inv : K.Sym slack slack (fun t => (B.R t).inv) t
  mom : K.Sym slack (q + slack) B.S t
  jac : K.Sym slack slack B.jacAmp t
  jacInv : K.Lo (-slack) (B.jacAmp t)
  rate : K.Sym slack slack B.rate t
  center_mag {ℓ : ℝ} : Level t ℓ → K.Mag ℓ (B.center t).2

/-- Properties of the phase on the comoving tube. -/
structure Phase (B : ℋ Route) (w : ℋ ZY) : Prop where
  pt : K.Sym slack 0 B.pt w
  p : K.Sym slack q B.p w
  τ : K.Sym slack q B.τ w
  dx : K.Sym slack slack B.dx w
  here : K.Sym slack 0 B.here (B.pt w)
  phi : K.Sym slack q B.phi (B.pt w)
  near : K.Bd (-0.40*q) (B.x w - (B.center w.1).1)
  close : K.Bd (0.60*q) (B.p w - (B.center w.1).2)
  carrier {ℓ : ℝ} : Level w.1 ℓ → K.Sym ℓ 0 (fun x => osc (B.phi x)) (B.pt w)
  envelope : K.Sym (0.61*q) 0
    (fun x => osc (B.phi (X.cons w.1 x) - x ⬝ᵥ (B.center w.1).2)) (B.x w)
  localize {x : ℋ (X 4)} (hx : K.Bd (-0.6*q) (x - B.pt w)) :
    K.Sym (0.51*q) 0 (fun x => osc (B.phi x - x ⬝ᵥ B.grad w)) x
  bend {v : ℋ (X 3)} : K.Bd (-0.6*q) v → K.Sym (0.51*q) 0 (B.χ w.1) v
  bend_time {v : ℋ (X 3)} :
    K.Bd (-0.6*q) v → K.Sym slack 0 (fun t => osc (B.χ t v)) w.1
  move {x : ℋ (X 4)} (hx : K.Bd (-0.6*q) (x - B.pt w)) :
    K.Bd (-0.59*q) (B.here x - w) ∧ K.Bd (0.42*q) (B.p (B.here x) - B.p w)
  velocity (i : Fin 3) :
    K.Bd (-0.8*q) (B.dx w i - pd (.inr i) B.g.ham (B.point w))
  eikonal : K.Bd (-0.2*q) (B.τ w + B.g.ham (B.point w))
  density : K.Bd (-0.3*q)
    (B.rate w.1 + (B.g.div (B.point w) + B.trace w) / 2)

end Route

/-- Phase demodulated to measure at detector center.
Here `x` is Eulerian. -/
def detectOsc [Cur] (P : Probe) (i : ℤ) (x : X 4) : ℂ :=
  let B := route P
  let z := B.pole probeEnd
  osc (B.phi (toPrint false i x) -
    (x - fromPrint false i z.1) ⬝ᵥ printEu false z.1 z.2)

/-- The geometry guarantees used by our packets. See `Q.GeometryAPI`. -/
class Geometry : Prop where
  level (P : Probe) (t : ℋ ℝ) : Safe P t → ∃ ℓ, Level t ℓ
  start {t : ℋ ℝ} : ordinary.Dom t 1 → Level t q
  finish {t : ℋ ℝ} : ordinary.Dom (t - probeEnd) 1 → Level t (q - j)
  regular (P : Probe) (t : ℋ ℝ) :
    Safe P t → Route.Regular (route P) t
  phase (P : Probe) (w : ℋ ZY) :
    InTube P w → Route.Phase (route P) w
  detector (P : Probe) (i : ℋ ℤ) {x : ℋ (X 4)} :
    K.Bd (-0.8*q) (x - fromPrint false i ((route P).pole probeEnd).1) →
    K.Sym (0.7*q) 0 (detectOsc P i) x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

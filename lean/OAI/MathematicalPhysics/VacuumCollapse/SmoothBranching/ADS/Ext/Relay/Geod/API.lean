module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Defs

/-!
# Geodesic toolkit: API

This API accompanies the vocabulary in `Geod.Defs`. It's for geometry made
of finite segments, in particular the relay and lenses. See ADS rgeo on the strip launches. Here:

* Stable geodesic flow (ordinary estimates, microanalytic estimates, arcs).
* Launching ray families, with the option of a patch across the strip.
  We shoot from quadratic strip jets, as in the manuscript's prescription
  with one free transverse second derivative. Does not include the WKB
  construction itself; the fields produced here can be used as inputs.
* First variations and exact identities for checking the Jacobi conditions
  along the strip center. Rather than an abstract bundle calculus we use
  the Hamiltonian formulation and tricks with two Jacobi columns, like
  expressing a column for the strip via the central pair by the
  `Shaft` ODE. For example `Shaft.Initial.rate` tells us exactly how
  to set a screen expansion using that free derivative, even with a
  twist and with very fine denominations.

Assembly contract: `Geod.Theory`. (Use that one constraint; subcontracts
are for internal use in assembling this toolkit.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc DSL
open ZoomCalc.Cart (size)
open scoped Matrix

set_option genSizeOf false
set_option genInjectivity false

/-! ## Ordinary flow stability -/

section
variable [Zoom]

def endpoint (g : Background K) (a : Phase K × K) : Phase K :=
  sail g a.1 a.2

/-- Integral-equation error in units, including initial discrepancy. -/
def residual (w : Scale) (g : Background K) (c : K → Phase K)
    (z : Phase K) (s t : K) : K :=
  size (w.un (defectZ (fun _ y => s • ham g y) 0 z c t))

/-- Shooting succeeded; the error bound holds and permits recentering. -/
structure Success (w : Scale) (g : Background K) (c : K → Phase K)
    (z : Phase K) (s b : K) : Prop where
  reach : Reaches g z s
  close (t) : t ∈ Icc (0 : K) 1 →
    size (w.un (track g z s t - c t)) ≤ b

/-- A different metric/elapsed time with `c` for its own trajectory,
sufficiently close, as a way of paying for the residual. -/
structure Peer (w : Scale) (g : Background K) (c : K → Phase K) (z : Phase K)
    (s : K) (g' : Background K) (s' : K) (ε : K) : Prop where
  solves : SolvesZ (fun _ y => s' • ham g' y) c (Icc 0 1)
  dt : |w.time (s' - s)| ≤ ε
  init : size (w.un (z - c 0)) ≤ ε
  metric (t) : t ∈ Icc (0 : K) 1 → size (g' (c t).1 - g (c t).1) ≤ ε
  grad (t) : t ∈ Icc (0 : K) 1 →
    size (gradG w g' (c t).1 - gradG w g (c t).1) ≤ ε

end

/-- Sufficient fee C for ordinary stability estimates. Uniform across Zoom. -/
structure Stability (B C : ℝ) : Prop where
  one_le : 1 ≤ C
  ivp :
    ∀ [Zoom] {w : Scale} {g : Background K} {c : K → Phase K} {L : K → K}
      {z : Phase K} {r s ε : K},
    Tank w (K.real B) r L g c s →
    (∀ t ∈ Icc (0 : K) 1, residual w g c z s t ≤ ε) →
    K.real C * ε ≤ r →
      Success w g c z s (K.real C * ε / 2)
  peer :
    ∀ [Zoom] {w : Scale} {g g' : Background K} {c : K → Phase K} {L : K → K}
      {z : Phase K} {r s s' ε : K},
    Tank w (K.real B) r L g c s →
    Peer w g c z s g' s' ε →
    K.real C * ε ≤ r →
      Success w g c z s (K.real C * ε / 2)

class StabilityAPI : Prop where
  stability (B : ℝ) : ∃ C, Stability B C
  lip :
    ∀ [Zoom] {w : Scale} {g : Background K} {c : K → Phase K} {L : K → K} {s B r : K},
    Tank w B r L g c s → ∀ {t}, t ∈ Icc 0 1 →
    ∀ {x y}, size (x - (c t).1) ≤ r * w.x → size (y - (c t).1) ≤ r * w.x →
      size (g x - g y) * w.x ≤ 4 * B * size (x-y) ∧
      size (gradG w g x - gradG w g y) * w.x ≤ 4 * L t * size (x-y)
  recenter :
    ∀ [Zoom] {w : Scale} {g : Background K} {c : K → Phase K} {L : K → K}
      {z : Phase K} {s B r b : K},
    Tank w B r L g c s →
    Success w g c z s b →
    b ≤ r / 2 →
      Tank w (B+1) (r/2) L g (track g z s) s
  reachesZero : ∀ [Zoom] (g : Background K) (z : Phase K), Reaches g z 0
  trackFlow :
    ∀ [Zoom] {g : Background K} {z : Phase K} {s},
    Reaches g z s →
      FlowZ (fun _ y => s • ham g y) (track g z s) (Icc 0 1)

export StabilityAPI (stability reachesZero)
namespace Tank
export StabilityAPI (lip recenter)
end Tank
namespace Reaches
export StabilityAPI (trackFlow)
end Reaches

section
variable [Zoom]

@[simp] theorem sail_zero (g : Background K) (z : Phase K) : sail g z 0 = z := by
  rw [sail_def, flowZ_self]

@[simp] theorem track_zero (g : Background K) (z : Phase K) (s : K) : track g z s 0 = z := by
  simp [track]

@[simp] theorem track_one (g : Background K) (z : Phase K) (s : K) :
    track g z s 1 = sail g z s := by
  simp [track]

theorem Reaches.flow {g : Background K} {z : Phase K} {s : K} (h : Reaches g z s) :
    FlowZ (fun _ => ham g) (sail g z) (uIcc 0 s) :=
  h

end

/-! ## Safe paths -/

section
variable [Zoom]

/-- A rendering scale at least as fine as the width in question. -/
def Fine (h : ℝ) (τ : Hy ℝ) : Prop :=
  ∃ (p : ℝ) (σ : K), Reads σ τ ∧ ExactPrice p σ ∧ 0 < p ∧ h ≤ p

/-- Extra assumptions on a parameterized family of metrics for joint
analyticity of endpoints. Only required on h-discs centered on the path. -/
structure JointMetric {A : Type} [Sub A] [Prices A] [Arcs A]
    (h : ℝ) (g : A → Background K) (v : A) (c : K → K4) : Prop where
  fair (t) : t ∈ Icc (0 : K) 1 →
    FairZ h (v, c t) (fun p => g p.1 p.2)
  lifts (v') : v' ∈ disc h v →
    LiftsOn (g v') {x | ∃ t ∈ Icc (0 : K) 1, x ∈ disc h (c t)}

structure Scale.Path (w : K → Scale) : Prop where
  arc_x : Arc (fun p => (w p).x)
  arc_p : Arc (fun p => (w p).p)
  arc_x_inv : Arc (fun p => (w p).x⁻¹)
  arc_p_inv : Arc (fun p => (w p).p⁻¹)

/-- Criterion for transport of sharper arcs. Normalization units can
themselves vary analytically. A candidate center path c, already built,
depends analytically on the arc parameter p after subtracting the launch
position (no such subtraction needed for momentum). It agrees through
some order d with the true path; the metrics preserve arcs through the
corresponding disc. -/
structure Corridor (d : ℝ) (w : K → Scale)
    (g : K → Background K) (z : K → Phase K) (s : K → K)
    (c : K → K → Phase K) : Prop where
  reach (p) : p ∈ delta → Reaches (g p) (z p) (s p)
  tank (p) : p ∈ delta → ∃ (B : ℝ) (r : K) (L : K → K),
    Tank (w p) (K.real B) r L (g p) (track (g p) (z p) (s p)) (s p) ∧ Low d r
  close (p) : p ∈ delta → ∀ t ∈ Icc (0 : K) 1,
    High d ((w p).un (track (g p) (z p) (s p) t - c p t))
  scales : Scale.Path w
  time : Arc s
  momentum : Arc (fun p => (z p).2)
  lifts (p) : p ∈ delta → LiftsOn (c p) (Icc 0 1)
  center (t) : t ∈ Icc (0 : K) 1 → Arc (fun p => c p t - ((z p).1, 0))
  metric (t) : t ∈ Icc (0 : K) 1 →
    ∀ e : K → K4, Arc e → (∀ p ∈ delta, High d (e p)) →
      Arc (fun p => g p ((c p t).1 + (w p).x • e p))

end

local macro "∀chart " A:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $e)

class TravelAPI : Prop where
  reads :
    ∀ [Zoom] {h : ℝ} {w : Scale} {g : Background K} {z : Phase K} {s : K}
      {τ : Hy ℝ} {g' : Hy (Background ℝ)} {z' : Hy (Phase ℝ)} {s' : Hy ℝ},
    Safe h w g z s →
    MetricModels h g g' (fun t => (track g z s t).1) →
    Fine h τ → Reads z z' → Reads s s' →
      Reads (sail g z s) (Raw.sail τ g' z' s')
  subtime :
    ∀ [Zoom] {h : ℝ} {w : Scale} {g : Background K} {z : Phase K} {s : K},
    Safe h w g z s →
    ∀ {t}, t ∈ Icc (0 : K) 1 → Safe h w g z (s*t)
  arc :
    ∀ [Zoom] {d : ℝ} {w : K → Scale} {g : K → Background K} {z : K → Phase K}
      {s : K → K} {c : K → K → Phase K},
    Corridor d w g z s c →
    ∀ t ∈ Icc (0 : K) 1, Arc (fun p => track (g p) (z p) (s p) t - ((z p).1, 0))
  joint :
    ∀ [Zoom], ∀chart A, ∀ {h : ℝ} {w : Scale} {g : A → Background K} {v : A}
      {z : Phase K} {s : K},
    Safe h w (g v) z s →
    JointMetric h g v (fun t => (track (g v) z s t).1) →
      FairZ (100*h) (v,z,s)
        (fun p => endpoint (g p.1) p.2 - ((sail (g v) z s).1, 0)) ∧
      ∀ p ∈ disc (100*h) (v,z,s),
        Reaches (g p.1) p.2.1 p.2.2 ∧
        High h (endpoint (g p.1) p.2 - sail (g v) z s)
  /-- Fixed-metric perturbations can use the same h for Safe. -/
  perturb :
    ∀ [Zoom] {h : ℝ} {w : Scale} {g : Background K} {z : Phase K} {s : K},
    Safe h w g z s →
      FairZ (100*h) (z,s) (fun p => endpoint g p - ((sail g z s).1, 0)) ∧
      ∀ p ∈ disc (100*h) (z,s),
        Safe h w g p.1 p.2 ∧ High h (endpoint g p - sail g z s)
  ode :
    ∀ [Zoom] {h : ℝ} {w : Scale} {g : Background K} {z : Phase K} {s : K},
    Safe h w g z s →
      HolAt (endpoint g) (z,s) ∧
      difZ (sail g z) s 1 = ham g (sail g z s)

namespace Safe
export TravelAPI (reads subtime joint perturb ode)
end Safe
namespace Corridor
export TravelAPI (arc)
end Corridor

/-! ## Ordinary first derivatives -/

section
variable [Zoom]

/-- Launch phase and time. -/
abbrev Data := Phase K × K

def Scale.norm (w : Scale) (a : Data) : K :=
  max (size (w.un a.1)) |w.time a.2|

def tangent (g : Background K) (a v : Data) : Phase K :=
  difZ (endpoint g) a v

def tangentVel (g : Background K) (a v : Data) : K4 :=
  difZ (fun b => vel g (endpoint g b)) a v

/-- Safe path with estimates through it (no uniform cost required on
any tube). -/
structure Budget (w : Scale) (B : K) (L : K → K) (g : Background K) (a : Data) : Prop where
  safe : ∃ h, Safe h w g a.1 a.2
  one_le : 1 ≤ B
  major {t} : t ∈ Icc 0 1 → 1 ≤ L t
  lifts_major : LiftsOn L (Icc 0 1)
  budget : (∫ᶻ t in (0 : K)..1, L t) ≤ B
  time : |w.time a.2| ≤ B
  momentum {t} : t ∈ Icc (0 : K) 1 → size (track g a.1 a.2 t).2 ≤ B * w.p
  bounds {t} : t ∈ Icc (0 : K) 1 →
    Bounds w B (L t) g (track g a.1 a.2 t).1

/-- Pointwise coupling criterion, comparing data on two different paths. -/
structure Tether (w : Scale) (L : K) (g : Background K) (z : Phase K)
    (g' : Background K) (z' : Phase K) (ε : K) : Prop where
  momentum : size (z.2 - z'.2) ≤ ε * w.p
  metric : size (g z.1 - g' z'.1) ≤ ε
  grad : size (gradG w g z.1 - gradG w g' z'.1) ≤ ε * L
  hess : size (hessG w g z.1 - hessG w g' z'.1) ≤ ε * L

end

/-- First derivatives with respect to phase and endpoint time; comparison
allowing also the background to change. -/
structure Sensitivity (B C : ℝ) : Prop where
  one_le : 1 ≤ C
  bound :
    ∀ [Zoom] {w : Scale} {L : K → K} {g : Background K} {a : Data},
    Budget w (K.real B) L g a →
    ∀ v, size (w.un (tangent g a v)) ≤ K.real C * w.norm v ∧
         size (tangentVel g a v) ≤ K.real C * w.norm v * w.p
  compare :
    ∀ [Zoom] {w : Scale} {L : K → K} {g g' : Background K} {a a' : Data} {ε : K},
    Budget w (K.real B) L g a →
    Budget w (K.real B) L g' a' →
    |w.time (a.2 - a'.2)| ≤ ε →
    (∀ t ∈ Icc (0 : K) 1,
      Tether w (L t) g (track g a.1 a.2 t) g' (track g' a'.1 a'.2 t) ε) →
    ∀ {D : K} {v v' : Data},
    w.norm v ≤ D → w.norm v' ≤ D → w.norm (v - v') ≤ ε * D →
      size (w.un (tangent g a v - tangent g' a' v')) ≤ K.real C * ε * D ∧
      size (tangentVel g a v - tangentVel g' a' v') ≤
        K.real C * ε * D * L 1 * w.p

class SensitivityAPI : Prop where
  sensitivity (B : ℝ) : ∃ C, Sensitivity B C

export SensitivityAPI (sensitivity)

/-! ## Action and Wronskians -/

section
variable [Zoom]

def energy (g : Background K) (z : Phase K) : K :=
  z.2 ⬝ᵥ vel g z / 2

/-- Skew form with sign d(momentum · d position). -/
def wr (η ρ : Phase K) : K :=
  η.2 ⬝ᵥ ρ.1 - ρ.2 ⬝ᵥ η.1

/-- Flow linearization at fixed time. -/
def move (g : Background K) (z η : Phase K) (s : K) : Phase K :=
  tangent g (z,s) (η,0)

structure Action (g : Background K) (z : Phase K) (s : K) : Prop where
  energy_eq : energy g (sail g z s) = energy g z
  pull (η) : (sail g z s).2 ⬝ᵥ (move g z η s).1 =
    z.2 ⬝ᵥ η.1 + s * wr η (ham g z)
  symplectic (η ρ) : wr (move g z η s) (move g z ρ s) = wr η ρ
  mixed (η) : wr (move g z η s) (ham g (sail g z s)) = wr η (ham g z)

end

class ActionAPI : Prop where
  energy_deriv :
    ∀ [Zoom] {g : Background K} {z : Phase K},
    HolAt g z.1 → (g z.1).IsSymm → (g z.1).det ≠ 0 →
      HolAt (energy g) z ∧ ∀ η, difZ (energy g) z η = wr η (ham g z)
  action :
    ∀ [Zoom] {h : ℝ} {w : Scale} {g : Background K} {z : Phase K} {s : K},
    Safe h w g z s →
    (∀ t ∈ Icc (0 : K) 1, ∀ x ∈ disc h (track g z s t).1, (g x).IsSymm) →
      Action g z s
  move_lifts :
    ∀ [Zoom] {h : ℝ} {w : Scale} {g : Background K} {z : Phase K} {s : K},
    Safe h w g z s →
      ∀ η, LiftsOn (fun t => move g z η (s*t)) (Icc 0 1)

export ActionAPI (energy_deriv)
namespace Safe
export ActionAPI (action move_lifts)
end Safe

/-! ## Shooting API -/

/-- Fee at which we give through-disc laws for the launch and patches.
(Wasteful constant to avoid tracking constants in callers.) -/
def fee (h : ℝ) : ℝ := 10^10 * h

section
variable [Zoom]

namespace Socket

structure Valid (d : Socket K) : Prop where
  section_ne : d.E.det ≠ 0
  regular : d.g.det ≠ 0
  symm : d.g.IsSymm
  pos_b : 0 < d.b
  pos_delta : 0 < d.delta

/-- Null extension, transverse in the positive sense. -/
structure Correct (d : Socket K) (p : K4) : Prop where
  restrict (i : Fin 3) : (d.Eᵀ *ᵥ p) i.castSucc = d.k i
  null : bil d.g⁻¹ p p = 0
  pos : 0 < -(d.n ⬝ᵥ (d.g⁻¹ *ᵥ p))

end Socket

/-- Cast parameters: launch label, restricted covector, time. -/
abbrev Cast := (Launch K × Launch K) × K

namespace Guide

variable (d : Guide K)

/-- `run` uncurried for analytic statements. -/
def fire (b : Cast) : Phase K := d.run b.1.1 b.1.2 b.2

/-- Central cast parameters for `a`. -/
def aim (a : Coord K) : Cast := ((a.1, d.j a.1), a.2)

/-- Law packet for an individual cast. -/
structure Laws (h : ℝ) (w : Scale) (d : Guide K) (b : Cast) : Prop where
  valid : (d.socket b.1.1 b.1.2).Valid
  safe : Safe h w d.g (d.start b.1.1 b.1.2) b.2
  null : energy d.g (d.fire b) = 0
  symm (x) : x ∈ disc h (d.fire b).1 → (d.g x).IsSymm
  hol_start : HolAt (fun z : Launch K × Launch K => d.start z.1 z.2) b.1
  hol : HolAt d.fire b
  time : difZ d.fire b (0,1) = ham d.g (d.fire b)
  pull (v : Cast) : (d.fire b).2 ⬝ᵥ (difZ d.fire b v).1 = b.1.2 ⬝ᵥ v.1.1
  wr_eq (v v' : Cast) : wr (difZ d.fire b v) (difZ d.fire b v') =
    v.1.2 ⬝ᵥ v'.1.1 - v'.1.2 ⬝ᵥ v.1.1

/-- Joint hypotheses for a `Guide`, supplementing readiness at one label
and parameter. -/
structure Joint {A : Type} [Sub A] [Prices A] [Arcs A]
    (h : ℝ) (d : A → Guide K) (v : A) (a : Coord K) : Prop where
  launch : FairZ h (v,a.1) (fun p => (d p.1).probe ((d v).q a.1) p.2)
  metric : JointMetric h (fun z => (d z).g) v (fun t => (d v).Z (a.1, a.2*t))

/-- For reporting the phase endpoint (position relative) and the metric
there together. -/
def report (x₀ : K4) (z : Phase K) : Phase K × Mat4 K :=
  (z - (x₀, 0), d.g z.1)

end Guide

/-- Relative high steadiness of a denominator along an arc. -/
def Steady (u : K → K) : Prop :=
  ∀ t ∈ delta, High 0 ((u t - u 0) / u 0)

namespace Guide

def target (d : Guide K) (a : Coord K) : Socket K :=
  d.socket a.1 (d.j a.1)

/-- Sharper arc hypotheses. Assumes the central trajectory through
all prefix endpoints varies by arcs (modulo launching position). The
cost of checking this is geometric. `Corridor.arc` can help.

In `launch` and `metric`, displacements are *constant* in the arc
parameter. -/
structure Along (h : ℝ) (w : K → Scale) (d : K → Guide K) (a : K → Coord K) : Prop where
  ready (p) : p ∈ delta → (d p).Ready h (w p) (a p)
  scales : Scale.Path w
  time : Arc (fun p => (a p).2)
  launch (e : Launch K) : High h e →
    Arc (fun p => (d p).probe ((d p).q (a p).1) ((a p).1+e))
  center (t) : t ∈ Icc (0 : K) 1 →
    Arc (fun p => (d p).ride ((a p).1,(a p).2*t) - ((d p).q (a p).1,0))
  metric (t) : t ∈ Icc (0 : K) 1 → ∀ e, High h e →
    Arc (fun p => (d p).g ((d p).Z ((a p).1,(a p).2*t) + e))
  steady_frame : Steady (fun p => ((d p).frame (a p).1).det)
  steady_b : Steady (fun p => ((d p).target (a p)).b)
  steady_delta : Steady (fun p => ((d p).target (a p)).delta)

end Guide

end

local macro "∀guide " h:ident w:ident d:ident a:ident ", " e:term : term =>
  `(∀ [Zoom] {$h : ℝ} {$w : Scale} {$d : Guide K} {$a : Coord K},
      Guide.Ready $h $w $d $a → $e)

/-- Shooting laws. In the rendering laws the raw scale may be the
wavelength. No relation to the segment is needed other than `Fine h`. -/
class ShootAPI : Prop where
  correct :
    ∀ [Zoom] {d : Socket K}, d.Valid → d.Correct d.root
  unique :
    ∀ [Zoom] {d : Socket K} {p : K4}, d.Valid → d.Correct p → p = d.root
  subtime :
    ∀guide h w d a, ∀ {t}, t ∈ Icc (0 : K) 1 → d.Ready h w (a.1, a.2*t)
  fire_laws :
    ∀guide h w d a, ∀ b ∈ disc (fee h) (d.aim a), d.Laws h w b
  fire_reads :
    ∀guide h w d a, ∀ {d' : Hy (Guide ℝ)} {τ : Hy ℝ},
    d.Models h d' a → Fine h τ →
    ∀ b ∈ disc (fee h) (d.aim a),
    ∀ {l k : Hy (Launch ℝ)} {s : Hy ℝ},
    Reads b.1.1 l → Reads b.1.2 k → Reads b.2 s →
      Reads (d.fire b) (Raw.run τ d' l k s)
  ride_fair :
    ∀guide h w d a, FairZ (fee h) a (fun b => d.report (d.Z a) (d.ride b))
  ride_joint :
    ∀ [Zoom], ∀chart A, ∀ {h : ℝ} {w : Scale} {d : A → Guide K} {v : A} {a : Coord K},
    (d v).Ready h w a → Guide.Joint h d v a →
      FairZ (fee h) (v,a)
        (fun p => (d p.1).report ((d v).Z a) ((d p.1).ride p.2))
  ride_pull :
    ∀guide h w d a, ∀ v : Coord K,
      (d.ride a).2 ⬝ᵥ difZ d.Z a v = d.j a.1 ⬝ᵥ v.1
  ride_time :
    ∀guide h w d a, difZ d.ride a (0,1) = ham d.g (d.ride a)
  ride_reads :
    ∀guide h w d a, ∀ {d' : Hy (Guide ℝ)} {τ : Hy ℝ} {a' : Hy (Coord ℝ)},
    d.Models h d' a → Fine h τ →
      Reads a a' → Reads (d.ride a) (Raw.ride τ d' a')
  arc_ride :
    ∀ [Zoom] {h : ℝ} {w : K → Scale} {d : K → Guide K} {a : K → Coord K},
    Guide.Along h w d a →
    ∀ e, High (fee h) e →
      Arc (fun p => (d p).report ((d p).Z (a p)) ((d p).ride (a p + e)))

namespace Socket.Valid
export ShootAPI (correct unique)
end Socket.Valid
namespace Guide
namespace Ready
export ShootAPI (subtime fire_laws fire_reads ride_fair ride_joint ride_pull ride_time ride_reads)
end Ready
namespace Along
export ShootAPI (arc_ride)
end Along
end Guide

/-! ## Strip patches -/

namespace Fringe
variable [Zoom]

/-- Cast parameters for patch trajectory. -/
def cast (f : Fringe K) (d : Guide K) (μ : K) (a : Coord K) : Cast :=
  ((f.m μ a.1, f.key d μ a.1), a.2)

/-- Tangent along leaf in (strip offset, ruling coordinates). -/
def leaf (f : Fringe K) (ℓ : Launch K) (v : Coord K) : K × Coord K :=
  (difZ f.tile ℓ v.1, v)

def du (f : Fringe K) (μ : K) (ℓ v : Launch K) : K :=
  difZ (Function.uncurry f.u) (μ,ℓ) (difZ f.tile ℓ v, v)

/-- A metric report plus scalar at a patch point. The scalar and
position are relative, allowing unbounded central values. -/
def report (f : Fringe K) (d : Guide K) (u₀ : K) (x₀ : K4) (p : K × Coord K) :=
  (f.u p.1 p.2.1 - u₀, d.report x₀ (f.trip d p.1 p.2))

structure Joint {A : Type} [Sub A] [Prices A] [Arcs A]
    (h : ℝ) (f : A → Fringe K) (v : A) (ℓ : Launch K) : Prop where
  launch : FairZ h (v,ℓ)
    (fun p => (f p.1).probe ((f v).tile ℓ) ((f v).base ℓ) p.2)

structure Along (h : ℝ) (f : K → Fringe K) (d : K → Guide K) (a : K → Coord K) :
    Prop where
  ready (p) : p ∈ delta → (f p).Ready h (d p) (a p).1
  launch (e : Launch K) : High h e →
    Arc (fun p => (f p).probe ((f p).tile (a p).1) ((f p).base (a p).1) ((a p).1+e))

structure Laws (h : ℝ) (w : Scale) (f : Fringe K) (d : Guide K) (μ : K) (a : Coord K) :
    Prop where
  launch : d.Laws h w (f.cast d μ a)
  time : difZ (f.trip d μ) a (0,1) = ham d.g (f.trip d μ a)
  /-- Eikonal launch identity propagated through the ruling. -/
  leaf (v : Coord K) :
    (f.trip d μ a).2 ⬝ᵥ
      difZ (Function.uncurry (f.hit d)) (μ,a) (f.leaf a.1 v) =
    f.du μ a.1 v.1

end Fringe

-- patch readiness hypotheses with Fringe Ready first for dot notation

local macro "∀patch " h:ident w:ident f:ident d:ident a:ident ", " e:term : term =>
  `(∀ [Zoom] {$h : ℝ} {$w : Scale} {$f : Fringe K} {$d : Guide K} {$a : Coord K},
      Fringe.Ready $h $f $d (Prod.fst $a) → Guide.Ready $h $w $d $a → $e)

class PatchAPI : Prop where
  /-- The scalar recipe also works off the region with geometric hypotheses. -/
  u_joint :
    ∀ [Zoom], ∀chart A, ∀ {h : ℝ} {f : A → Fringe K} {v : A} {ℓ : Launch K},
    Fringe.Joint h f v ℓ →
      FairZ (fee h) (v,(0:K),ℓ) (fun p => (f p.1).u p.2.1 p.2.2 - (f v).base ℓ)
  du_zero :
    ∀ [Zoom] {h : ℝ} {f : Fringe K} {d : Guide K} {ℓ : Launch K},
    f.Ready h d ℓ → ∀ v, f.du 0 ℓ v = d.j ℓ ⬝ᵥ v
  fair :
    ∀patch h w f d a, FairZ (fee h) ((0:K),a)
      (f.report d (f.base a.1) (d.Z a))
  laws :
    ∀patch h w f d a, ∀ {μ : K} {c : Coord K},
    (μ,c) ∈ disc (fee h) ((0:K),a) → f.Laws h w d μ c
  joint :
    ∀ [Zoom], ∀chart A,
    ∀ {h : ℝ} {w : Scale} {f : A → Fringe K} {d : A → Guide K} {v : A} {a : Coord K},
    (f v).Ready h (d v) a.1 → (d v).Ready h w a →
    Fringe.Joint h f v a.1 → Guide.Joint h d v a →
      FairZ (fee h) (v,(0:K),a)
        (fun p => (f p.1).report (d p.1) ((f v).base a.1) ((d v).Z a) p.2)
  reads :
    ∀patch h w f d a, ∀ {f' : Hy (Fringe ℝ)} {d' : Hy (Guide ℝ)} {τ : Hy ℝ},
    f.Models h f' a.1 → d.Models h d' a → Fine h τ →
    ∀ {μ : K} {c : Coord K}, (μ,c) ∈ disc (fee h) ((0:K),a) →
    ∀ {μ' : Hy ℝ} {c' : Hy (Coord ℝ)}, Reads μ μ' → Reads c c' →
      Reads (f.trip d μ c) (Raw.trip τ f' d' μ' c')
  arc :
    ∀ [Zoom] {h : ℝ} {w : K → Scale} {f : K → Fringe K}
      {d : K → Guide K} {a : K → Coord K},
    Fringe.Along h f d a → Guide.Along h w d a →
    ∀ {μ : K} {e : Coord K}, High (fee h) μ → High (fee h) e →
      Arc (fun p => (f p).report (d p)
        ((f p).base (a p).1) ((d p).Z (a p)) (μ, a p + e))

namespace Fringe
namespace Joint
export PatchAPI (u_joint)
end Joint
namespace Ready
export PatchAPI (du_zero fair laws joint reads)
end Ready
namespace Along
export PatchAPI (arc)
end Along
end Fringe

/-! ## Locality and elementary transformations -/

section
variable [Zoom]

/-- Affine change of the ambient coordinates. -/
structure Motion where
  A : Mat4 K
  c : K4

namespace Motion
variable (m : Motion)

def pos (x : K4) : K4 := m.A *ᵥ x + m.c

def phase (z : Phase K) : Phase K :=
  (m.pos z.1, (m.A⁻¹)ᵀ *ᵥ z.2)

/-- Input agreement through the germ of a central trajectory. Labels
for `d'` differ from labels for `d` by a launch translation. -/
structure Match (h : ℝ) (d d' : Guide K) (a : Coord K) (e : Launch K) : Prop where
  det : m.A.det ≠ 0
  price : Price (-h) m.A
  launch : ∃ p, ∀ l ∈ disc p a.1,
    d'.q (l+e) = m.pos (d.q l) ∧ d'.lead (l+e) = m.A *ᵥ d.lead l ∧ d'.j (l+e) = d.j l
  metric (t) : t ∈ Icc (0 : K) 1 →
    ∃ p, ∀ x ∈ disc p (d.Z (a.1,a.2*t)),
      d.g x = m.Aᵀ * d'.g (m.pos x) * m.A

end Motion

/-- Position-independent extra agreement needed for matching patches.
The tile and base can differ by additive constants. -/
def Fringe.Match (f f' : Fringe K) (ℓ e : Launch K) : Prop :=
  ∃ p, ∀ l ∈ disc p ℓ,
    f.probe (f.tile ℓ) (f.base ℓ) l =
      f'.probe (f'.tile (ℓ+e)) (f'.base (ℓ+e)) (l+e)

def retime (k : K) (z : Phase K) : Phase K :=
  (z.1, k • z.2)

end

class MatchAPI : Prop where
  ride :
    ∀ [Zoom] {h : ℝ} {w w' : Scale} {d d' : Guide K}
      {a : Coord K} {e : Launch K} {m : Motion},
    m.Match h d d' a e → d.Ready h w a → d'.Ready h w' (a+(e,0)) →
      ∀ b ∈ disc (fee h) a, d'.ride (b+(e,0)) = m.phase (d.ride b)
  patch :
    ∀ [Zoom] {h : ℝ} {w w' : Scale} {f f' : Fringe K} {d d' : Guide K}
      {a : Coord K} {e : Launch K} {m : Motion},
    m.Match h d d' a e → f.Match f' a.1 e →
    d.Ready h w a → d'.Ready h w' (a+(e,0)) →
    f.Ready h d a.1 → f'.Ready h d' (a.1+e) →
      ∀ {μ}, High (fee h) μ →
      ∀ b ∈ disc (fee h) a,
        f'.trip d' μ (b+(e,0)) = m.phase (f.trip d μ b) ∧
        f'.u μ (b.1+e) - f'.base (a.1+e) = f.u μ b.1 - f.base a.1
  scale :
    ∀ [Zoom] {g : Background K} {z : Phase K} {s k : K},
    Reaches g z s → k ≠ 0 →
      Reaches g (retime k z) (s/k) ∧ sail g (retime k z) (s/k) = retime k (sail g z s)

namespace Motion.Match
export MatchAPI (ride patch)
end Motion.Match
namespace Reaches
export MatchAPI (scale)
end Reaches

/-! ## Reduced Jacobi equation (shaft)

This trick makes computations involving one *leaf* of a strip much
easier when we already know a *central* congruence. Here a leaf holds
the strip level fixed, while "central" picks the rays where the strip
offset μ is zero.

Choose two Jacobi columns of the central congruence, orthogonal to
velocity, one column shared with the leaf (it preserves the tile value).
Call the columns U (shared) and N (other). Compute their Gram matrix C.
Compare them with the two leaf columns U and V. At launch V matches N
(positions). Through the segment, decompose V as

`V = a U + b N + r velocity` (positions).

The coefficient b is the registration determinant of the patch. By
Wronskian conservation, with e the twist pairing of U and N,

`C (a', b') = (-e b, e a - kappa)`.

Here kappa, also conserved, is directly controllable by the free second
derivative in the strip launch. This gives a first-order system for the
leaf frame in central coordinates. No tiny pitch or normalization
denominators appear in this system.
-/

section
variable [Zoom]

def unpack (x : K4) : Coord K :=
  (fun i => x i.castSucc, x (Fin.last 3))

namespace Guide
variable (d : Guide K)

def heading (a : Coord K) : K4 :=
  difZ d.Z a (0,1)

def jac (a : Coord K) : Mat4 K :=
  basis4 (fun i => difZ d.Z a (Pi.single i 1, 0)) (d.heading a)

/-- Back transformation of vectors. -/
def toChart (a : Coord K) (x : K4) : Coord K :=
  unpack ((d.jac a)⁻¹ *ᵥ x)

end Guide

namespace Fringe
variable (f : Fringe K) (d : Guide K)

def shift (a : Coord K) : K4 :=
  difZ (fun μ => f.hit d μ a) 0 1

def correction (a : Coord K) : Coord K :=
  d.toChart a (f.shift d a)

/-- Leaf Jacobian determinant divided by central one (rank-one formula). -/
def ratio (a : Coord K) : K :=
  1 + difZ f.tile a.1 (f.correction d a).1

/-- Heading mismatch per unit strip offset at zero. -/
def mismatch (a : Coord K) : K4 :=
  difZ (fun μ => difZ (f.hit d μ) a (0,1)) 0 1 -
    difZ d.heading a (f.correction d a)

end Fringe

abbrev Mat2 (A : Type) := Matrix (Fin 2) (Fin 2) A
abbrev Vec2 (A : Type) := Fin 2 → A

/-- Two-column Gram matrix. -/
def gram (g : Mat4 K) (X Y : K4) : Mat2 K :=
  !![bil g X X, bil g X Y; bil g Y X, bil g Y Y]

def tails (u v : Launch K) : Mat2 K :=
  !![u 1, v 1; u 2, v 2]

/-- Data for shaft computation at a fixed launch label. -/
structure Shaft where
  d : Guide K
  f : Fringe K
  ℓ : Launch K
  u : Launch K
  v : Launch K

namespace Shaft
variable (o : Shaft)

def tv : K := difZ o.f.tile o.ℓ o.v
def leafV : Launch K := o.v - o.tv • o.f.bias o.ℓ

def twist : K :=
  difZ o.d.j o.ℓ o.u ⬝ᵥ o.v - difZ o.d.j o.ℓ o.v ⬝ᵥ o.u

def kappa : K :=
  o.tv * (difZ o.f.tilt o.ℓ o.v + o.f.focus o.ℓ * o.tv)

def jac (s : K) := o.d.jac (o.ℓ,s)

def L (s : K) : K4 := o.d.heading (o.ℓ,s)
def g (s : K) : Mat4 K := o.d.g (o.d.Z (o.ℓ,s))

def U (s : K) : Phase K := difZ o.d.ride (o.ℓ,s) (o.u, 0)
def N (s : K) : Phase K := difZ o.d.ride (o.ℓ,s) (o.v, 0)
def V (s : K) : Phase K :=
  difZ (Function.uncurry (o.f.trip o.d)) (0,o.ℓ,s) (o.f.leaf o.ℓ (o.leafV, 0))

/-- Gram matrix of *central* columns U,N. -/
def C (s : K) : Mat2 K := gram (o.g s) (o.U s).1 (o.N s).1

/-- Gram matrix of *leaf* columns U,V. -/
def G (s : K) : Mat2 K := gram (o.g s) (o.U s).1 (o.V s).1

/-- Change of screen basis (leaf tail components). -/
def lo : Mat2 K := tails o.u o.leafV

def M (s : K) : K4 := o.f.mismatch o.d (o.ℓ,s)

/-- V position in chart coordinates. -/
def coord (s : K) : Coord K := (o.leafV,0) + o.tv • o.f.correction o.d (o.ℓ,s)

def a (s : K) : K := ((tails o.u o.v)⁻¹ *ᵥ Fin.tail (o.coord s).1) 0
def b (s : K) : K := o.f.ratio o.d (o.ℓ,s)
def r (s : K) : K := (o.coord s).2

def coeff (s : K) : Vec2 K := ![o.a s, o.b s]

def rhs (s : K) (p : Vec2 K) : Vec2 K :=
  (o.C s)⁻¹ *ᵥ ![-o.twist * p 1, o.twist * p 0 - o.kappa]

def change (s : K) : Mat2 K := !![1, o.a s; 0, o.b s]

/-- Launch axes. They annihilate the restricted covector; u annihilates
the strip coordinate also, but v must be transverse to it. -/
structure Axes : Prop where
  j_zero_ne : o.d.j o.ℓ 0 ≠ 0
  ju : o.d.j o.ℓ ⬝ᵥ o.u = 0
  jv : o.d.j o.ℓ ⬝ᵥ o.v = 0
  tile_u : difZ o.f.tile o.ℓ o.u = 0
  u_ne : o.u ≠ 0
  tv_ne : o.tv ≠ 0

structure Ready (h : ℝ) (w : Scale) (s : K) : Prop where
  guide : o.d.Ready h w (o.ℓ,s)
  fringe : o.f.Ready h o.d o.ℓ
  axes : o.Axes

/-- Initial identities. In particular we can impose rate of length
change for V. -/
structure Initial : Prop where
  twist : o.twist = difZ o.f.tilt o.ℓ o.u * o.tv
  tails : (tails o.u o.v).det ≠ 0
  lo : o.lo.det ≠ 0
  j_leafV : o.d.j o.ℓ ⬝ᵥ o.leafV = 0
  tile_leafV : difZ o.f.tile o.ℓ o.leafV = o.tv
  jac_zero : (o.jac 0).det ≠ 0
  v_zero : (o.V 0).1 = (o.N 0).1
  g_zero : o.G 0 = o.C 0
  a_zero : o.a 0 = 0
  b_zero : o.b 0 = 1
  r_zero : o.r 0 = 0
  rate : difZ o.G 0 1 1 1 = difZ o.C 0 1 1 1 - 2 * o.kappa

/-- Identities valid without invertibility. -/
structure Frame (s : K) : Prop where
  shared :
    difZ (Function.uncurry (o.f.trip o.d)) (0,o.ℓ,s) (o.f.leaf o.ℓ (o.u,0)) = o.U s
  orth_ll : bil (o.g s) (o.L s) (o.L s) = 0
  orth_u : bil (o.g s) (o.L s) (o.U s).1 = 0
  orth_n : bil (o.g s) (o.L s) (o.N s).1 = 0
  orth_v : bil (o.g s) (o.L s) (o.V s).1 = 0
  wr_un : wr (o.U s) (o.N s) = o.twist
  wr_uv : wr (o.U s) (o.V s) = 0
  wr_nv : wr (o.N s) (o.V s) = -o.kappa
  hol_l : HolAt o.L s
  hol_g : HolAt o.g s
  hol_u : HolAt o.U s
  hol_n : HolAt o.N s
  hol_v : HolAt o.V s
  hol_c : HolAt o.C s
  hol_gram : HolAt o.G s
  det_iff : (o.jac s).det ≠ 0 ↔ (o.C s).det ≠ 0

/-- Identities using invertibility of the central chart. -/
structure Law (s : K) : Prop where
  hol_a : HolAt o.a s
  hol_b : HolAt o.b s
  hol_r : HolAt o.r s
  coord : (o.coord s).1 = o.a s • o.u + o.b s • o.v
  position : (o.V s).1 = o.a s • (o.U s).1 + o.b s • (o.N s).1 + o.r s • o.L s
  mism :
    o.tv • o.M s =
      difZ o.a s 1 • (o.U s).1 + difZ o.b s 1 • (o.N s).1 + difZ o.r s 1 • o.L s
  v_rate :
    (difZ o.V s 1).1 =
      o.a s • (difZ o.U s 1).1 + o.b s • (difZ o.N s 1).1 +
      o.r s • difZ o.L s 1 + o.tv • o.M s
  pivot : bil (o.g s) (o.U s).1 (o.M s) = -difZ o.f.tilt o.ℓ o.u * o.b s
  shaft :
    o.C s *ᵥ ![difZ o.a s 1, difZ o.b s 1] =
      ![-o.twist * o.b s, o.twist * o.a s - o.kappa]
  gram : o.G s = (o.change s)ᵀ * o.C s * o.change s
  gram_rate :
    let P := o.change s
    let D := !![0, difZ o.a s 1; 0, difZ o.b s 1]
    difZ o.G s 1 = Dᵀ * o.C s * P + Pᵀ * difZ o.C s 1 * P + Pᵀ * o.C s * D

/-- Liftability along segment. -/
structure Through (I : Set K) : Prop where
  l : LiftsOn o.L I
  g : LiftsOn o.g I
  u : LiftsOn o.U I
  n : LiftsOn o.N I
  v : LiftsOn o.V I
  c : LiftsOn o.C I
  gram : LiftsOn o.G I

end Shaft
end

local macro "∀shaft " o:ident s:ident ", " e:term : term =>
  `(∀ [Zoom] {h : ℝ} {w : Scale} {$o : Shaft} {$s : K},
      Shaft.Ready $o h w $s → $e)

class ShaftAPI : Prop where
  toChart :
    ∀guide h w d a, (d.jac a).det ≠ 0 →
      Function.LeftInverse (d.toChart a) (difZ d.Z a) ∧
      Function.RightInverse (d.toChart a) (difZ d.Z a)
  det_launch :
    ∀guide h w d a,
      (d.jac (a.1,0)).det = (d.frame a.1).det * K.sqrt (d.target a).delta
  initial : ∀shaft o s, o.Initial
  frame : ∀shaft o s, o.Frame s
  law : ∀shaft o s, (o.jac s).det ≠ 0 → o.Law s
  through : ∀shaft o s, o.Through (uIcc 0 s)
  solves :
    ∀shaft o s, (∀ t ∈ uIcc 0 s, (o.jac t).det ≠ 0) →
      SolvesZ o.rhs o.coeff (uIcc 0 s)

namespace Guide.Ready
export ShaftAPI (toChart det_launch)
end Guide.Ready
namespace Shaft.Ready
export ShaftAPI (initial frame law through solves)
end Shaft.Ready

/-! ## Assembly -/

/-- Geodesic toolkit. -/
class Theory : Prop where
  stability : StabilityAPI
  travel : TravelAPI
  sensitivity : SensitivityAPI
  action : ActionAPI
  shoot : ShootAPI
  patch : PatchAPI
  matchAPI : MatchAPI
  shaft : ShaftAPI

attribute [instance] Theory.stability Theory.travel Theory.sensitivity Theory.action
  Theory.shoot Theory.patch Theory.matchAPI Theory.shaft

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod

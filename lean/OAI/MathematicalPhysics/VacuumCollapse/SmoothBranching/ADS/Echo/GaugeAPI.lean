module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Gauge operators for the echo solver

Trivializing the Cartan system as in ADS qecho involves two de Rham
problems relative to the wall: integrating the curvature, and integrating
pure-gauge connections. We also use an absolute problem in top degree (a
divergence primitive) in an auxiliary construction related to Bianchi.

`GaugeTheory` gives solution operators compatible with the echo palettes
(including analytic motions). Crucially the operators are pointwise in the
phase, and depend only on the closed input and the strip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open ZoomCalc Wave Wave.Lab
open WCart

variable [Request] [Design] [Block]

namespace Gauge

structure Closed₁ (u : KV 4 → Form1 K) : Prop where
  skew (x) : x ∈ kTube → Skew1 (u x)
  closed (x) : x ∈ kTube → d1 u x = 0
  wall (x) : kZ x = 0 → u x = 0

structure Closed₂ (u : KV 4 → Form2 K) : Prop where
  skew (x) : x ∈ kTube → Skew2 (u x)
  closed (x) : x ∈ kTube → Closed u x
  wall (x) : kZ x = 0 → TraceZero (Collar.tail x) (u x)

structure Primitive₁ (u : KV 4 → Form1 K) (v : KV 4 → Hyp.M5 K) : Prop where
  skew (x) : x ∈ kTube → Skew (v x)
  eqn (x) : x ∈ kTube → d0 v x = u x
  wall (x) : kZ x = 0 → v x = 0

structure Primitive₂ (s : Strip) (u : KV 4 → Form2 K) (v : KV 4 → Form1 K) : Prop where
  skew (x) : x ∈ kTube → Skew1 (v x)
  eqn (x) : x ∈ kTube → d1 v x = u x
  wall (x) : kZ x = 0 → v x = 0
  radial (x) : x ∈ kTube → s.Collar x → Radial v x

def Primitive₄ (u : KV 4 → K) (v : KV 4 → KV 4) : Prop :=
  ∀ x ∈ kTube, ∑ i, Cal.D i (fun y => v y i) x = u x

end Gauge

variable [Loom]

class GaugeTheory where
  gauge₁ : Strip → (KV 4 → Form1 K) → KV 4 → Hyp.M5 K
  gauge₂ : Strip → (KV 4 → Form2 K) → KV 4 → Form1 K
  gauge₄ : Strip → (KV 4 → K) → KV 4 → KV 4

  gauge₁_congr (s) {u v} : Set.EqOn u v kTube → gauge₁ s u = gauge₁ s v
  gauge₂_congr (s) {u v} : Set.EqOn u v kTube → gauge₂ s u = gauge₂ s v
  gauge₄_congr (s) {u v} : Set.EqOn u v kTube → gauge₄ s u = gauge₄ s v
  gauge₁_zero (s) : gauge₁ s 0 = 0
  gauge₂_zero (s) : gauge₂ s 0 = 0
  gauge₄_zero (s) : gauge₄ s 0 = 0

  gauge₁_works {X R : Type} [Reps X R] {F : Family X} {w} {u : X → TField (Form1 K)}
      (hv : F.Valid) (hb : F.Bulk w u) (hc : ∀ a ∈ F.dom, ∀ θ, Gauge.Closed₁ (u a θ)) :
    F.Bulk (w - 1000*F.k) (fun a θ => gauge₁ (F.strip a) (u a θ)) ∧
    ∀ a ∈ F.dom, ∀ θ, Gauge.Primitive₁ (u a θ) (gauge₁ (F.strip a) (u a θ))
  gauge₂_works {X R : Type} [Reps X R] {F : Family X} {w} {u : X → TField (Form2 K)}
      (hv : F.Valid) (hb : F.Bulk w u) (hc : ∀ a ∈ F.dom, ∀ θ, Gauge.Closed₂ (u a θ)) :
    F.Bulk (w - 1000*F.k) (fun a θ => gauge₂ (F.strip a) (u a θ)) ∧
    ∀ a ∈ F.dom, ∀ θ, Gauge.Primitive₂ (F.strip a) (u a θ) (gauge₂ (F.strip a) (u a θ))
  gauge₄_works {X R : Type} [Reps X R] {F : Family X} {w} {u : X → TField K}
      (hv : F.Valid) (hb : F.Bulk w u) :
    F.Bulk (w - 1000*F.k) (fun a θ => gauge₄ (F.strip a) (u a θ)) ∧
    ∀ a ∈ F.dom, ∀ θ, Gauge.Primitive₄ (u a θ) (gauge₄ (F.strip a) (u a θ))

export GaugeTheory (gauge₁ gauge₂ gauge₄ gauge₁_congr gauge₂_congr gauge₄_congr
  gauge₁_zero gauge₂_zero gauge₄_zero gauge₁_works gauge₂_works gauge₄_works)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

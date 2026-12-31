module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.EnergyAPI

/-!
# The interior vector-field argument: Leg interface

This is an a priori estimate for metrics
on expanding balls, or sectors thereof, in wave gauge with controlled
source and suitable data. It allows for a background and cosmological
constant and gives (up to a loss parameter) inverse-time decay.

As in the Wide estimate we use Ultra with absolute big-O constants.
The slab is in coordinates already translated in time so the pulse
arrives sufficiently to the interior of the cone. `σ⁻¹` is a size
parameter absorbing input and logarithmic losses; the final decay
bounds will have losses by fixed powers of `σ⁻¹`. `ε` is a smallness
parameter, to capture much finer estimates (e.g. for reading off
radiation).

The metric `g₀` here is a comparison background which on the collar
agrees with the solution itself. Its inverse must be suitably adapted to
the cone; for convenience we allow a conformal scalar `c` to compensate
for a possible larger multiple of the Minkowski matrix.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Topology Ultra PDE Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-- Setting of the dispersive estimate. `g₀` and `g` are background
and solution metrics. `lam` in `Ric = lam g`, `c` optional positive
factor. -/
structure Setup where
  slab : Slab
  g₀ : V 4 → Mat 4 4
  g : V 4 → Mat 4 4
  lam : ℝ
  c : V 4 → ℝ

namespace Setup

variable (s : Setup)

def A (p : V 4) := (s.g p)⁻¹

def A₀ (p : V 4) := (s.g₀ p)⁻¹

def b (p : V 4) := s.A p - eta 4

def b₀ (p : V 4) := s.A₀ p - eta 4

def conformalBackground (p : V 4) := s.c p • s.A₀ p - eta 4

def h (p : V 4) := s.g p - s.g₀ p

def B (p : V 4) := s.A p - s.A₀ p

def long (p : V 4) : ℝ := bil (s.B p) (η p) (η p)

/-- Improved inverse component, with trace correction. -/
def corrected (p : V 4) : V 4 :=
  s.B p *ᵥ η p + ((s.A p * s.h p).trace / 2) • (s.A p *ᵥ η p)

/-- Wave gauge difference. -/
def gap (p : V 4) := H s.g p - H s.g₀ p

def defect (p : V 4) := Coord.ricci s.g₀ p - s.lam • s.g₀ p

structure Regular (N : ℕ) (p : V 4) : Prop where
  metric : Coord.IsMetricAt ↑(N + 2 : ℕ) s.g p
  reference : Coord.IsMetricAt ↑(N + 2 : ℕ) s.g₀ p
  vacuum : ∀ᶠ q in 𝓝 p, Coord.ricci s.g q = s.lam • s.g q

def Wall : Prop :=
  ∀ p, s.slab.here p → s.slab.φ p ≤ 1 → outflow (s.A p) (grad s.slab.φ p)

end Setup

/-- Annular estimates for the reference and its conformal multiplier,
including longitudinal gains. -/
structure Background (s : Hy Setup) (N : ℕ) (σ ν : Hy ℝ) (p : Hy (V 4)) : Prop where
  val : J N ν (dev s.g₀) p
  der : J N (ν / t p) (grad s.g₀) p
  hess : J N (ν / t p ^ 2) (grad (grad s.g₀)) p
  lam : s.lam ≲ ν / t p ^ 2
  factor : J N ν (fun q => s.c q - 1) p
  derFactor : J N (ν / t p) (grad s.c) p
  two : J N (ν * θ p)
    (fun q => bil (s.conformalBackground q) (η q) (η q)) p
  one : J N (σ ^ 3 * Real.sqrt (θ p))
    (fun q => s.conformalBackground q *ᵥ η q) p

namespace Leg

/-- Inputs to the Leg estimate. In time coordinates after a suitable
translation, the pulses are interior to the domain; on its outer collar
the metric is the comparison background.

Powers in the scale comparisons are just for definiteness. -/
structure Solution (s : Hy Setup) (N : ℕ) (σ ε : Hy ℝ) : Prop where
  order : 12 ≤ N
  small : σ ≺ 1
  scales : Ev (0 < σ ∧ 0 < ε ∧ ε ≤ σ ^ 64 ∧ (ε⁻¹) ^ 8 ≤ s.slab.a)
  logs : σ * Real.log s.slab.b ≲ 1
  sector : Sector s.slab
  regular : Ev (∀ p, s.slab.here p → s.Regular N p)
  collar : Ev (∀ p, s.slab.here p → nearEdge p → s.g =ᶠ[𝓝 p] s.g₀)
  background {p : Hy (V 4)} : Ev (s.slab.here p) → Background s N σ (ε ^ 2) p
  defect {p : Hy (V 4)} : Ev (s.slab.here p) → J N (σ⁻¹ / t p ^ 3) s.defect p
  gauge {p : Hy (V 4)} : Ev (s.slab.here p) → J (N + 1) (σ⁻¹ / t p ^ 2) s.gap p
  initial {p : Hy (V 4)} : Ev (s.slab.here p) → Ev (t p = s.slab.a) →
    J (N + 1) (σ⁻¹ / t p) s.h p

/-- Output. Besides metric decay there are estimates on

* inverse metric differences and their improved longitudinal components
  (`corrected` uses a trace adjustment);
* the projection of the flat wave operator applied to the difference;
  this is very small, useful for reading off radiation.
-/
structure Decay (s : Hy Setup) (N : ℕ) (σ ε : Hy ℝ) (p : Hy (V 4)) : Prop where
  field : J (N - 6) ((σ⁻¹) ^ 20 / t p) s.h p
  inverse : J (N - 6) ((σ⁻¹) ^ 20 / t p) s.B p
  corrected : J (N - 6) ((σ⁻¹) ^ 42 * Q p / t p ^ 2) s.corrected p
  long : J (N - 6) ((σ⁻¹) ^ 42 * Q p / t p ^ 2) s.long p
  projected (i j : Fin 3) :
    J (N - 6) (ε / t p ^ 2) (fun q =>
      bil (wavePrincipal (eta 4) s.h q) (tangent i q) (tangent j q)) p

/-- Decay under sector outflow assumption, or initially even if
no outflow is known. -/
class Estimate : Prop where
  decay {s : Hy Setup} {N : ℕ} {σ ε : Hy ℝ} :
    Solution s N σ ε → ∀ p : Hy (V 4), Ev (s.slab.here p) →
      (Ev (t p = s.slab.a) ∨ Ev s.Wall) →
      Decay s N σ ε p

end Leg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR

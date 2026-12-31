module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

open Stabilization

/-!
# The periodic linearization-stability question (principal result B)

Expansion, with fixed echo and zero inflow variation, at the neutral member
of A. A **mode** here is any regular supported periodic metric variation
annihilated by the linearized vacuum equation; in particular, no reduction
condition is imposed. Can it remain periodic at quadratic order?

We give a normal form on the *space* of modes (not just the quotient). Even
with periodicity weakened to any positive power of the echo:

* Each mode is uniquely a canonical mode plus pure gauge, with a unique
  supported periodic generator.
* The canonical modes are linearly parametrized by `V d`, solve the
  linearized reduced and constraint equations and have seam data as
  in A; thus we have coordinates on the quotient by periodic gauges.
* **For each representative itself**, extendibility by a periodic quadratic
  vacuum correction (in the same regular supported class) is exactly the
  vanishing of the prescribed quadric map `Q` at the corresponding parameter.

Hence in particular the set of directions, i.e. nonzero cone modulo scalars,
is exactly the projective zero set, unchanged under powering the echo.
See also the converse algebraic results on specifying this locus.

Conventions:

* E-torus; zero across the rim, i.e. supported off the open `outside`.
  Cylinder C^r regularity. Gauge generators C^(r+1).
* Smooth reduced field coordinates as in A. E.g. taking Taylor coefficients
  in rescaled metric variables instead gives the same question: invertible
  pointwise smooth change, also invertible on jets, identity across the rim
  on zero perturbations and preserving these cylinder classes.
* `weft`: vacuum operator, packed Einstein stress-density of the physical
  metric; `dWeft`: linearization w.r.t. those coordinates;
  `drape`: ordinary infinitesimal diffeomorphism action, Lie derivative of
  the physical metric likewise expressed in those coordinates.
  All use `.e` (expanding) conventions.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => V 4

/-- Regular supported fields: C^r, spatial torus. -/
structure Supported (outside : Set (V 3)) (r : ℕ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Ground E) : Prop where
  regular : v.Class r univ
  per : v.Per univ
  vanish : ∀ t, EqOn (v t) 0 outside

/-- Regular supported cylinder fields, period P. -/
structure Cycle (P : ℝ) (outside : Set (V 3)) (r : ℕ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Ground E) : Prop
    extends Supported outside r v where
  periodic : Function.Periodic v P

def Mode (P : ℝ) (outside : Set (V 3)) (u : Ground G)
    (r : ℕ) (h : Ground G) : Prop :=
  Cycle P outside r h ∧ dWeft .e u h = 0

/-- Terms through quadratic degree of the vacuum equation vanish.

Subtract the background residual to allow working on the full torus.
On and near the allowed support (`outside` complement),
the background is vacuum. Elsewhere this just tests an unchanged
residual on a region of unchanged metric. Here the little-o test is
pointwise, equivalently O(ε³) at a regular sliced background by
smooth dependence on ε. -/
def JetOK (u h k : Ground G) : Prop :=
  ∀ z, (fun ε : ℝ => weft .e (u + ε • h + ε^2 • k) z - weft .e u z)
    =o[𝓝 0] (fun ε : ℝ => ε^2)

def pureGauge (u : Ground G) (w : Ground X) : Ground G :=
  Ground.curry (drape .e u w)

variable {d : ℕ}

structure Normal (P : ℝ) (outside : Set (V 3)) (u : Ground G)
    (Q : V d →L[ℝ] V d →L[ℝ] V d) (H : V d →ₗ[ℝ] Ground G) (r : ℕ) : Prop where
  exists_repr {h} : Mode P outside u r h →
    ∃ x w, Cycle P outside (r+1) w ∧ h = H x + pureGauge u w
  unique_repr {x y w v} : Cycle P outside (r+1) w → Cycle P outside (r+1) v →
    H x + pureGauge u w = H y + pureGauge u v → x = y ∧ w = v
  mode (x) {w} : Cycle P outside (r+1) w →
    Mode P outside u r (H x + pureGauge u w)
  extend (x) {w} : Cycle P outside (r+1) w →
    ((∃ k, Cycle P outside r k ∧ JetOK u (H x + pureGauge u w) k) ↔ Q x x = 0)

/-- Periodic deformations conclusion of B. -/
def Property (P : ℝ) (outside : Set (V 3)) (s : Scene) (u : Ground G)
    (embed : V d → Phase G) (Q : V d →L[ℝ] V d →L[ℝ] V d) (top : ℝ) : Prop :=
  15 ≤ top ∧
  ∃ H : V d →ₗ[ℝ] Ground G,
    (∀ x, (H x).pair 0 = embed x ∧ s.dF u (H x) = 0 ∧ s.dC u (H x) = 0) ∧
    ∀ (m : ℕ), 0 < m → ∀ (r : ℕ), 15 ≤ r → (r : ℝ) ≤ top →
      Normal (m * P) outside u Q H r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# The filled collar ([V] N1–2)

After choosing the rim close enough to H the inner solution on the wedge
has been filled in a region enclosing the rim. Here we record what the
fill provides. Later, the exterior problem uses the solution near the
rim as boundary data.

* `Collar`: output of filling. See also `Intake` for analytic inputs.
* `CollarTrace`: properties near the rim in enlarged exterior coords.
* `glue`: join a collar to an exterior solution (see `Game` for
  requirements, `Seam` and `Patch` for results of gluing).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER Wedge

variable {c : Source.Config}

/-- Properties of the filled inner solution up to the collar. -/
structure Filled (s : Station c) (D : Drum) (η : ℝ) (p : Aug.Play c)
    (r : Rim) (f : TenF) : Prop where
  periodic : Cyl.Periodic f s.L
  reg : COn (Aug.mid c) f r.core
  high : COn ((c.r + 400 : ℕ) : ℕ∞) f (r.core \ range p.ray)
  temporal : ∀ x ∈ r.core, Temporal (tensor f x)
  wave : ∀ x ∈ r.core, (s.law .inner).F f x = 0
  agree : ∀ x ∈ r.core, ∀ᶠ y in 𝓝 x, y ∈ p.domain → f y = p.g y
  small : ∀ x ∈ r.core \ p.domain, ‖D.rel (p.psi x)‖ < η
  /-- Added side has bounded high derivatives (even approaching tip). -/
  bounded : ∃ C : ℝ, ∀ w : List (Fin 4), w.length ≤ c.r + 400 →
    ∀ x ∈ r.core \ p.domain, ‖pds w f x‖ ≤ C
  included : MapsTo p.psi r.core D.full
  /-- The upper-graph gap increases strictly along future causal vectors. -/
  barrier : ∀ x ∈ r.core \ p.domain, IsTime (tensor f x) dtCov
    (grad4 (fun y => D.v (p.psi y) - D.hi (D.θ (p.psi y))) x)

/-- Nonstandard estimates and fixed choice of rim. -/
structure Collar (s : Station c) (D : Drum) (K : Scale) (b η : ℝ) (p : ℋ (Aug.Play c))
    (r : Rim) (f : ℋ TenF) : Prop where
  good : r.Good s.L (s.G .inner) (s.H .inner)
  close : r.Close (s.H .inner) η
  filled : Ev (Filled s D η p r f)
  gain : ∀ w : List (Fin 4), w.length + 1 ≤ Aug.mid c →
    ∀ x : ℋ (X 4), Ev (x ∈ r.core \ p.domain) →
      K.Bd (-b) (pds w f x - pds w (s.g .inner) x)

/-- Exact equation in the collar in the enlarged exterior coordinates.
There are no channels present in this annulus. -/
structure CollarTrace (s : Station c) (r : Rim) (u : TenF) : Prop where
  periodic : Cyl.Periodic u s.L
  high : COn ((c.r + 400 : ℕ) : ℕ∞) u r.collar
  temporal : ∀ x ∈ r.collar, Temporal (tensor u x)
  wave : ∀ x ∈ r.collar, (r.law s.toBackground).F u x = 0

namespace Rim

/-- Glue an enlarged exterior to a fill, yielding the new interior. -/
def inner (r : Rim) (f e : TenF) : TenF := fun x =>
  if r.R ≤ r.ρ x then f x else pullTen r.out e x

/-- The original-size exterior. We take the standard post-rim extension,
even though the enlarged chart may already use a modified clock there. -/
def outer (r : Rim) (f e : TenF) : TenF := fun x =>
  if rad x ≤ 1 then e x else pullTen (cross .outer) (r.inner f e) x

/-- Glue an enlarged exterior to a fill, yielding both metrics on the original cylinders. -/
def glue (r : Rim) (f e : TenF) : Side → TenF
  | .inner => r.inner f e
  | .outer => r.outer f e

/-- Candidate new station from the gluing (given horizons and mark). -/
def station (r : Rim) (s : Station c) (p : Aug.Play c) (f e : TenF)
    (H : Side → Horizon) (m : Mark) : Station c where
  L := s.L
  g := r.glue f e
  mark := m
  H := H
  par := s.par
  profile := p.profile
  slots := p.slots

end Rim

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

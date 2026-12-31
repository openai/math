module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.RayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.BridgeLaunch

/-!
# Geometric realization of the optical lens

The fields used by the abstract singularity argument are obtained by shooting
normal rays from the radial edge, and reading off first arrivals on scri.
We need the lens properties for a single cylinder (including quadratic support),
and stability of the lens in the compact-time convergence topology.

See also `Bridge/API` for families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter Topology Kerr
open scoped ContDiff

namespace Cyl

variable (c : Cyl) (f : V 3 → ℝ)

/-- The lens for the radial edge `f`. Sources and sky labels use the two
spheres at time zero, respectively at the edge and at scri. As usual,
fields are total; we use ray-tracing data near the winners. -/
def lens : Lens where
  wins y z :=
    ∃ r, c.Winner (c.cap f) r ∧ c.label 0 r.dst = sph.incl y ∧ r.src = edgePt f (sph.incl z)
  hit z :=
    let a := c.hit (launch f (sph.incl z))
    if ha : a ⬝ᵥ a = 1 then ⟨a,ha⟩ else z
  time z := c.time (launch f (sph.incl z))
  slope t z := (c.shot t (launch f (sph.incl z))).2.2

/-- Hypotheses on a single cylinder with a radial edge. -/
structure HasLens (M : ℕ) : Prop where
  good : c.Good 6 M
  edge : c.Edge 6 f
  full : c.Full (c.cap f)

end Cyl

namespace Bridge

/-- Basic geometric correspondence and stability. -/
class CoreAPI : Prop where
  sound {c : Cyl} {f M} : c.HasLens f M → (c.lens f).Sound

  hit {c : Cyl} {f M} {y z : sph 2} : c.HasLens f M →
    (c.lens f).wins y z → c.Hit (launch f (sph.incl z)) ∧
    c.hit (launch f (sph.incl z)) = sph.incl y

  single {c : Cyl} {f M} : c.HasLens f M →
    ((c.lens f).Single ↔ c.Single (c.cap f))

  gap {c : Cyl} {f M} : c.HasLens f M →
    ((c.lens f).Gap ↔ c.Gap (c.cap f))

  time {c : Cyl} {f M} {y z : sph 2} : c.HasLens f M →
    (c.lens f).wins y z → (c.lens f).time z = c.cut (c.cap f) 0 (sph.incl y)

  slopes {c : Cyl} {f M} : c.HasLens f M →
    ∀ t (a : V 2) (v : V 2),
    let S := c.cap f
    let q := (c.cut S 0 (sph.param t a), a)
    (∃ z, (c.lens f).wins ((sph.stereo t).symm a) z ∧ (c.lens f).slope t z = v) ↔
    ∃ p, c.Active S (c.faceChart t q) p ∧ c.slope t q p = v

  near {ι : Type} {l : Filter ι} {ci : ι → Cyl} {c : Cyl} {fi f M} :
    c.HasLens f M → Cyl.Tends 6 M l ci c → Cyl.EdgeTends 6 l ci c fi f →
    Lens.Near l (fun i => (ci i).lens (fi i)) (c.lens f)

end Bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

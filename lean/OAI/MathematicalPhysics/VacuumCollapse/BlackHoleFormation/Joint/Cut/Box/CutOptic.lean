module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.Box

/-!
# Last leg

Optical interface on a single fixed far tile. We work in the angular
chart of the attached face. Label a transverse null ray going *back*
from that face by its starting point and by a slope (characterizing the
tangential momentum up to scale).

`Optic.Ok` includes:

* Regularity through depth zero, and null sheet calculus
  (`calibration` provides an optical function sweeping rays
  normal to the screen on a family of paraboloids).
* A proper lift of the cut to ray labels (active slopes). For these
  rays there is also a continuous footpoint at the gate, accounting
  for every gate seed from which the cut point is reached.
* Each active slope gives a quadratic support for the cut in its
  vicinity. There is no restriction on multiplicity or degeneracy.
* Clearance test for an open cone missing the painted region
  (`clear`). Applies e.g. to an inactive ray direction.

See §21.1, Proposition 'Horizon directions', and 'Transverse arrivals and phase maps' of VI
for context.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box

set_option autoImplicit false

noncomputable section
@[expose] public section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

structure Optic (B : Box) (b : Bool) where
  /-- Difference quotient in ray depth (`x 0`). -/
  vel : (ℝ × (ℝ × V 2) × V 2) → V 4
  active : V 2 → Set (V 2)

namespace Optic

variable {B : Box} {b : Bool} (r : Optic B b)

abbrev Face := ℝ × V 2

abbrev Param := ℝ × Face × V 2

/-- Position along ray determined by a label. -/
def F (z : Param) : V 4 := B.pos b z.2.1 + z.1 • r.vel z

/-- Null condition and normalization by `x 0` along a leg. -/
structure Leg (z : Param) : Prop where
  depth : r.F z 0 = z.1
  causal : B.g.causal (r.F z) (-fderiv ℝ r.F z (1,0))
  contact : ∃ k > 0, ∀ d : Param,
    bil (B.g.mat (r.F z)) (fderiv ℝ r.F z (1,0)) (fderiv ℝ r.F z d) =
      k * (d.2.1.1 - z.2.2 ⬝ᵥ d.2.1.2)

def foot (a p : V 2) : V 3 := sp (r.F (B.G, (B.phi b a, a), p))

structure Ok : Prop where
  cd : ∀ (q : Face) (_ : q.1 < B.last) (p : V 2), ContDiffAt ℝ 1 r.vel (0,q,p)
  leg : ∀ (q : Face) (_ : q.1 < B.last) (p : V 2),
    ∀ᶠ z in 𝓝 (0,q,p), r.Leg z
  reach : ∀ (q : Face) (_ : q.1 < B.last) (p : V 2),
    ∀ᶠ z in 𝓝 ((0 : ℝ),q,p), 0 ≤ z.1 →
      Far.t (r.F z) < B.last ∧ B.Causal (r.F z) (B.pos b z.2.1)
  slope_inj : ∀ (q : Face) (_ : q.1 < B.last) (p : V 2),
    ∀ᶠ z in 𝓝 (((0 : ℝ),q,p),p),
      z.1.1 ≠ 0 → r.F z.1 = r.F (z.1.1,z.1.2.1,z.2) → z.1.2.2 = z.2

  /-- Optical potential local near any face point, uniformly as
  the parabola's linear coefficient varies. -/
  calibration : ∀ (q : Face) (_ : q.1 < B.last) (u : V 2) (C : ℝ),
    ∃ f : V 2 → V 4 → ℝ,
      ContDiffAt ℝ 1 (Function.uncurry f) (u,B.pos b q) ∧
      (∀ᶠ z in 𝓝 (u,B.pos b q), B.g.WTimeAt (f z.1) z.2) ∧
      ∀ᶠ z in 𝓝 (u,(0 : ℝ),q),
        f z.1 (r.F (z.2.1, z.2.2, z.1 + (2 * C) • z.2.2.2)) =
        z.2.2.1 - (z.1 ⬝ᵥ z.2.2.2 + C * (z.2.2.2 ⬝ᵥ z.2.2.2))

  proper : ∀ K : Set (V 2), IsCompact K →
    IsCompact {z : V 2 × V 2 | z.1 ∈ K ∧ z.2 ∈ r.active z.1}

  foot_cts : ∀ a, ∀ p ∈ r.active a,
    ContinuousAt (Function.uncurry r.foot) (a,p)
  feet : ∀ a, r.foot a '' r.active a = B.feet ((sph.stereo b).symm a)

  support : ∀ a : V 2, ∃ U ∈ 𝓝 a, ∃ C : ℝ, 0 ≤ C ∧
    ∀ v ∈ U, ∀ p ∈ r.active v, ∀ w ∈ U,
      B.phi b w - B.phi b v ≤ p ⬝ᵥ (w-v) + C * ‖w-v‖^2

  clear : ∀ (a : V 2) (d : V 4),
    (∀ p ∈ r.active a,
      bil (B.g.mat (B.pos b (B.phi b a,a)))
        (r.vel (0,(B.phi b a,a),p)) d < 0) →
    ∀ᶠ z in 𝓝 (a,d,(0 : ℝ)), 0 < z.2.2 →
      B.pos b (B.phi b z.1,z.1) + z.2.2 • z.2.1 ∉ B.painted

end Optic

class OpticAPI : Prop where
  exists_optic : ∀ {B : Box}, B.Good → ∀ b, ∃ r : B.Optic b, r.Ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box

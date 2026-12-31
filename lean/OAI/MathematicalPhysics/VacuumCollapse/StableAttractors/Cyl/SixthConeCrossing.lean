module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeBase

/-!
# H-crossing and central rays for V I–J

Here and in the central sky API, a ray through `(t,z)`:
* with a visit to the open tube later, uses leg `past` (forward problem);
* with a visit earlier, uses leg `future` (adjoint problem).

For either case `hTime` and `hLabel` identify its H crossing. The
label here is the generator label of the **crossing point**, not
the asymptotic label of the ray. These coordinates will be regular
for, and near, rays of this type, provided the starting event is not
on the rim.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray Set

def Central (g : Pair) (l : Leg) (R t : ℝ) (z : Phase 3) : Prop :=
  ∃ u, ((l = .past ∧ t < u) ∨ (l = .future ∧ u < t)) ∧
    Segment (g .inner) t u z (tube 1) ∧ len (flow (g .inner) 0 t u z).1 < R

variable (g : Pair) (h : Side → Horizon) (t : ℝ) (z : Phase 3)

def hTime : ℝ :=
  sInf {u | Segment (g .inner) t u z (tube 1) ∧
    gap (h .inner) (event u (flow (g .inner) 0 t u z)) = 0}

def hEvent : X 4 :=
  event (hTime g h t z) (flow (g .inner) 0 t (hTime g h t z) z)

def hLabel : X 3 :=
  horFlow .inner (g .inner) (h .inner) (hTime g h t z) 0 (X.tail (hEvent g h t z))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

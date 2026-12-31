module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Volley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericMusic

/-!
# Volley for an ambient rule

Full contract for Cd, with the extra tag for Cf. At a suitable cap take
a predicate `small` on probe cubes having finite-rank behavior (a rule).
Obtain resonant kicks among small cubes if all the off-resonance responses
are small. Everything with a privacy requirement.

Use an empty choir for kicks with no slow variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Bichar Stab
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed

namespace Passage
variable (d : Passage)
def hit := pRay d.g d.A d.z d.t
def event := tx d.t d.hit.1
def rate := skyRate (d.g d.event) d.hit.2
def normalize := sky (d.g d.event) d.hit.2
end Passage

abbrev Chord (u : Arena) := HC (u.panel.Space × Tensor 0 u.panel.M)

abbrev Backdrop := Set (V 4) → Prop

variable [Tracks]

/-- The private trial cubes, at which smallness will be tested. -/
structure Ready (u : Arena) (p : Page) (r : Choir) (c : Backdrop) (x : Chord u) : Prop where
  extra : ∃ q, Path (p, 0) q ∧ u.panel.Extra u.G (u.choir r) p q x
  fixed : Ev (OnCube duo (x.1.2 = (u.G (p, 0)).2))
  tubes : ∃ S, c S ∧ Tube duo (u.star p).I S (u.panel.metric x.1) ∧
    Tube duo (r.metric (u.star p).toTake) S (unmask x.2)

def goal (u : Arena) (p : Page) (r : Choir) (c : Backdrop) (e : V 4)
    (small : Chord u → Prop) : Target (Chord u) where
  g x := u.panel.metric x.1
  m x := unmask x.2
  ok := Ready u p r c
  small := small
  r := r.r
  tag := u.tag p r e

structure SkyVolley (u : Arena) (p : Page) (c : Backdrop) (d : Passage) (U : Set (V 3)) :
    Prop where
  between : d.t ∈ Set.uIoo d.A d.B
  through : Through d.g keyhole d.A d.z d.B
  op : IsOpen U
  ne : U.Nonempty
  pos : ∀ q ∈ U, 0 < d.rate q
  volley {r : Choir} {small : Chord u → Prop} :
    r.OK (u.star p).toTake → Rule (p, 0) (u.panel.Extra u.G (u.choir r) p) small →
    Volley d (goal u p r c d.event small) (d.normalize '' U)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Restore
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalEmission

/-!
# Properness in the full development

Escape from the retained region cannot give accumulation in MG except by
the inner exit wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
@[expose] public section

open SmoothBranching

open Set Filter Topology Kerr

namespace Deck
variable {S : Scene} (d : Deck S)

/-- Weak consequence of the cylindrical optical estimates. -/
def Access : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ d.cyl.dom, x z ∈ Ioo 0 ε →
    ∃ t, ∀ w ∈ d.cyl.dom, t ≤ w 0 → d.cyl.Chron z w

def Away (T : Set S.N) : Prop :=
  ∃ r : ℝ, r < wallX ∧ ∀ y ∈ T ∩ S.L, x (d.c y) ≤ r

structure Proper (p : Place S.N) : Prop where
  closed : ∀ T ⊆ S.R, d.Away T → closure (p.e '' T) ⊆ p.e '' S.R
  onto : d.Away S.R → p.e '' S.R = univ
  /-- Also at deleted and infinity boundaries. -/
  separated (x : p.M) (y) (hy : y ∈ S.A \ S.R) :
    ∃ U ∈ 𝓝 x, ∀ᶠ z in 𝓝[S.R] y, p.e z ∉ U

end Deck

class ProperAPI : Prop where
  proper {S : Scene} {p : Place S.N} {f : News} {d : Deck S} :
    S.Restored p f → Emission S.g S.R S.a S.γ → d.Ok → d.Access → d.Proper p

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

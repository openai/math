module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Pattern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasTheater

/-!
# Profiles backing a spacetime metric

For rough forward solution we ask for a profile on each chamber,
matching physical values up to negligible error, and control of
gauge settings. This is in addition to field assumptions on the
metric (costs, periodicity and vacuum residual).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false

@[expose] public section

open Ultra Cyl House
open Render (VField)
open scoped ContDiff FastInstances FastInstances.Normed

structure RawBasket (w : Theater) (G : Hy Fabric) : Prop where
  chamber (b : Bool) :
    ∃ P : Hy Pattern, Pattern.Bank w.toLoc b P ∧
    ∀ x : Hy (V 4), Ev (x ∈ Way.field) →
    ∀ j : ℕ, jnorm j (fun y => (P.toCanon w.site b).U (y, 0) - outU b G y) x ≺₀[w.scale.poly] 1
  gauge :
    ∃ β : Hy VField,
      Ev (IsCd ∞ β) ∧
      (∀ j : ℕ, β ≲g[w.scale.sub, cdGauge j] w.scale.a ^ 2) ∧
      CdNegl w.site.K (gau w.desk.d G - gau w.desk.d w.desk.base - β)

/-- Backing, allowing negligible error also in the metric itself. -/
def Basket (w : Theater) (G : Hy Fabric) : Prop :=
  ∃ G' : Hy Fabric, CdNegl w.site.K (G' - G) ∧
    Ev (Echo w.site.ticks G') ∧ RawBasket w G'

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

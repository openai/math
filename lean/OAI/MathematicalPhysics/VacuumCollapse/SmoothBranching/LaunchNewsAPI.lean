module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.QuietCenter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs

/-!
# Smooth division in a valid collar
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Complement: the smooth divided Weyl condition in CLK's definition
follows automatically for valid collars. -/
class NewsDivisionAPI : Prop where
  divided {f : News} {X : News.Collar} (hX : X.Valid f) {x : V 4} (hx : x ∈ NP.scri) :
    ∃ U ∈ 𝓝 x, ∃ W : V 4 → T4 4, ContDiffOn ℝ ∞ W U ∧
      ∀ y ∈ U ∩ X.body, Coord.weyl X.g y = X.Ω y • W y

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Anchor

/-!
# Moving an anchor past a paste
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

set_option autoImplicit false

@[expose] public section

open scoped ContDiff

class AnchAPI : Prop where
  paste [Request] [Design] [Moment] {δ : ℝ} {z : Rep}
      {P Q R : Piece} {D f g a b} :
    P.Paste Q R ∞ D f g a b → Anchored δ z P → Anchored δ z R

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

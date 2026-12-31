module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps.Pipeline

/-!
# Effective lift with two whole caps

The variant of `LiftAPI` with both caps reaching to their vertex.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

open DeckStat Bichar

class TwinLiftAPI : Prop where
  lift {k n N : ℕ} {p : Pair} {R : ℝ} {F : Side → DN} {zone : Set (V 4)} {g : Met} {b : Glow} :
    2*k + 100 ≤ n → n ≤ N → p.Starts N zone g b → p.Complete n R F → p.a = 0 →
      ∃ P : Plan, P.TwinReady k zone g b ∧ P.B = p.B

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Caps

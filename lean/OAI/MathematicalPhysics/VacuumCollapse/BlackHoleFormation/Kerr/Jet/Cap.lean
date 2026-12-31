module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel

/-!
# Price caps on differentiated fields

Basic notation `Cap Z x k b f s`: at the hyperpoint `x`, all derivatives
of the field `f` through order `k` in the directions `Z` are big-O of the
scale `s` (or little-o, if `b`). No finiteness or spanning requirement on `Z`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching

variable {z : Zone} {ι : Type*}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Cap (Z : ι → Jet z (V 4)) (x : ∀ [UIdx], z.Loc) (k : ℕ) (b : Bool)
    (f : Jet z E) (s : Hy ℝ) : Prop :=
  ∀ (l : List ι), l.length ≤ k → ‖Ds Z l f x‖ ≲{b} s

/-- Coordinate directions; `Ds (cart z)` is definitionally `Ps`. -/
def cart (z : Zone) (i : Fin 4) : Jet z (V 4) :=
  const z (Pi.single i 1)

abbrev PCap (x : ∀ [UIdx], z.Loc) (k : ℕ) (b : Bool) (f : Jet z E) (s : Hy ℝ) :=
  Cap (cart z) x k b f s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

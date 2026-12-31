module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reprise

/-!
# Common emitter badge
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter

/-- Chosen once, pre-probe: all launches can issue emitters with these
common parameters. See `Issued`. -/
class Badge where
  x : ℕ → V 3
  decay : ℕ → ℝ

variable [Badge] [Refrain] [Stride] [BaseStation]

def Badge.profile (n : ℕ) : Emitter.Profile :=
  ⟨World.disk, Refrain.T n, x n, decay n⟩

class Issued [Reprise] [IField] : Prop where
  spec : ∀ᶠ n in atTop, Spec (Reprise.ρ n) (Badge.profile n) (IField.phys n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit

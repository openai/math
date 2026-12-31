module

public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales

/-!
# Scales for optical transmission
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

variable [Epoch]

-- Stop δ-reduction to a long string of successors (inside expressions
-- with Fin, etc.).

private opaque sealOrder (n : ℕ) : {m : ℕ // m = n} := ⟨n, rfl⟩

/-- Jet order through which to tune the aperture maps. -/
def txJ : ℕ := (sealOrder (10000 * Epoch.num a_stage)).val

theorem txJ_eq : txJ = 10000 * Epoch.num a_stage :=
  (sealOrder _).property

@[expose] section
open scoped Price

def apε : ℝ := 0.0001 / ((txJ : ℝ) + 1)

/-- Natural aperture scale along wires. -/
@[price_unfold]
def aperture [Cur] (h : ℝ) : ℝ := H.val ^ (-(h + apε))

/-- Scale of optical tuning controls. -/
@[price_unfold]
def txScale : ℋ ℝ := H.val ^ (-dr/10)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic

/-!
# Cargo interface lemmas

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.Good

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology

lemma lower {c : Cargo} {k n : ℕ} (h : c.Good k) (hle : n ≤ k) :
    c.Good n :=
  { h with
    inlet := h.inlet.lower hle
    edge := fun h' => (h.edge h').of_le (by exact_mod_cast hle) }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.Good

module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalCyl

/-!
# The fixed late cylinder for VI

Times `[0,∞)`, outer boundary Scri, inner wall just behind the horizon. The optical
analysis uses both boundaries; the retained development uses neither. Coordinate
scale normalized near unit mass.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Kerr Optics

/-- Inner wall depth. -/
def wallX : ℝ := 1000001 / 2000000

lemma wallX_pos : 0 < wallX := by norm_num [wallX]
lemma wallX_lt_two : wallX < 2 := by norm_num [wallX]

/-- Fixed-slab optical cylinder in conformal metric `m`. -/
abbrev stage (m : V 4 → Mat 4 4) : Cyl :=
  ⟨m, wallX, Ici 0⟩

/-- Corresponding physical metric in unit-mass normalization. -/
def unitPhysical (m : V 4 → Mat 4 4) : Lor (flat 4) :=
  Lor.ofSlice (fun z => (x z)⁻¹ ^ 2 • m z)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

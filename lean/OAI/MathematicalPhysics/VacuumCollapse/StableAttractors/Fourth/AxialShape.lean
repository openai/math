module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase
public import Mathlib.Data.Prod.Lex
public import Mathlib.Tactic.DeriveFintype

/-!
# The indices shared by the block and physical systems
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

noncomputable section

@[expose] public section

set_option backward.isDefEq.respectTransparency.types false in
/-- Which wave system we are using locally: standalone auxiliary C or X,
or the reduced metric equation. Some applications also include a second
copy of the system driven by the first one. -/
inductive Shape
  | c | x | red
  deriving DecidableEq, Fintype, Repr

namespace Shape

/-- Physical field component for one copy. -/
abbrev Idx : Shape → Type
  | .c | .x => Fin 4
  | .red => ER.IdS

instance (k : Shape) : DecidableEq k.Idx := by cases k <;> infer_instance
instance (k : Shape) : Fintype k.Idx := by cases k <;> infer_instance
instance (k : Shape) : Nonempty k.Idx := by cases k <;> infer_instance

abbrev count : Shape → ℕ
  | .c | .x => 1
  | .red => 3

instance (k : Shape) : NeZero k.count := by cases k <;> infer_instance

/-- Index of propagation block for one copy. Constraint, shear, restoring vector,
in that order, for `red`. -/
abbrev Block (k : Shape) := Fin k.count

/-- Index of propagation block for systems with two copies. -/
abbrev Pair (k : Shape) := Bool ×ₗ k.Block

/-- Fiber dimension in the axial system. -/
abbrev dim (k : Shape) (b : k.Block) : ℕ := if b.val = 1 then 2 else 4

instance (k : Shape) (b : k.Block) : NeZero (k.dim b) := by
  unfold dim; split <;> infer_instance

/-- Constructor for a block in the two-copy system. Use in particular
instead of an ordinary pair in inequalities, so Lean infers the correct
(lexicographic) order instance. -/
abbrev pair (k : Shape) (i : Bool) (b : k.Block) : k.Pair := toLex (i, b)

end Shape

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

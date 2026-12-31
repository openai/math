module

public import Mathlib.Topology.Instances.Matrix

/-!
# Local workaround for a matrix topology instance diamond

Use `sb_fix_matrix` in the file scope, as needed. This is only a
workaround for the current toolchain. In `Matrix.Norms.Elementwise`,
the direct topology and the one projected from the seminormed group
structure are definitionally equal, but need semireducible transparency
due to an auxiliary definition. For instance, synthesis of
`Norm (V 4 →L[ℝ] Mat 4 4)` can get stuck here. We make that particular
auxiliary definition unfoldable at instances transparency. When porting
to a new toolchain, check if the workaround is still needed.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

set_option linter.auxLemma false in
/-- Allow instance synthesis across a diamond on the topology of matrices
by giving an auxiliary definition the local `implicit_reducible` attribute. -/
scoped macro "sb_fix_matrix" : command =>
  `(attribute [local instance_reducible] instTopologicalSpaceMatrix._aux_1)

end OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

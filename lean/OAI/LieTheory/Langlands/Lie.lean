module

public import Mathlib.Topology.Algebra.Group.Matrix
public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs
import OAI.NumberTheory.Langlands.LocalFieldReal
import OAI.NumberTheory.Langlands.LieUnits

/-!
# Matrix Lie groups over archimedean local fields

Instance for GL and field units via `OAI.NumberTheory.Langlands.LieUnits`.
-/

public section

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

instance (priority := 90) : IsMatrixLie Kˣ := by
  let := archAlgebra K
  have : FiniteDimensional ℝ K := .of_locallyCompactSpace ℝ
  infer_instance

instance (n : ℕ) : IsMatrixLie (MGL n K) := by
  let := archAlgebra K
  have : FiniteDimensional ℝ K := .of_locallyCompactSpace ℝ
  infer_instance

end OAI.LieTheory.Langlands

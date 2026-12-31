module

public import OAI.NumberTheory.Langlands.ED.Closure
public import OAI.NumberTheory.Langlands.ED.CoreExtension
import OAI.NumberTheory.Langlands.ED.PencilClosure

/-! Pencil and core extension for the standard ED ensemble.
Use `open scoped OAI.NumberTheory.Langlands.ED.Standard`.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Standard

open scoped Standard

scoped instance pencil : PencilExtension := by
  exact pencilExtension

scoped instance core : CoreAPI := by
  exact coreAPI

end OAI.NumberTheory.Langlands.ED.Standard

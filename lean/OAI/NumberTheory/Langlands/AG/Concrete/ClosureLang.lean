module

public import OAI.NumberTheory.Langlands.AG.Lang
import OAI.NumberTheory.Langlands.AG.Lang.ByLang

/-!
# Lang and matrix solution closures
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

@[scoped instance 100]
theorem langAPI (k : Type) [Field k] : LangAPI k := by
  exact Lang.byLang k

@[scoped instance 100]
theorem langMatrixAPI : LangMatrixAPI := by
  exact Lang.byMatrix

end OAI.NumberTheory.Langlands.AG.Concrete

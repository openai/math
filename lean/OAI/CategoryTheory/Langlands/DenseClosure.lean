module

public import OAI.NumberTheory.Langlands.TensorDense
public import OAI.CategoryTheory.Langlands.ActionRealization.DenseAction
import OAI.CategoryTheory.Langlands.DenseBuild.DenseProduct
import OAI.CategoryTheory.Langlands.DenseBuild.DenseActionProof
import OAI.CategoryTheory.Langlands.DenseBuild.DenseExtensionProof
import OAI.CategoryTheory.Langlands.DensityClosure

/-!
# Closure for tensor realizations
-/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

theorem tensorRealization : TensorRealization := by
  constructor
  intro C D _ _ F d T i
  obtain ⟨m, a, h⟩ := DenseBuild.exists_product d i
  exact h.realization d

theorem tensorExtension : TensorExtension := DenseBuild.extension

theorem actionRealization : ActionRealization := DenseBuild.action

end OAI.CategoryTheory.Langlands

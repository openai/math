module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Total sets in inner product spaces
-/

public section

noncomputable section

namespace OAI.Analysis.Langlands

open scoped InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

lemma ext_inner_of_total (f : ι → E) (hf : Dense (Submodule.span 𝕜 (Set.range f) : Set E))
    {x y : E} (h : ∀ i, ⟪x, f i⟫_𝕜 = ⟪y, f i⟫_𝕜) :
    x = y := by
  have : innerSL 𝕜 x = innerSL 𝕜 y :=
    ContinuousLinearMap.ext_on hf (by rintro _ ⟨i, rfl⟩; exact h i)
  exact ext_inner_right 𝕜 fun z => DFunLike.congr_fun this z

lemma ext_inner_of_total_left (f : ι → E)
    (hf : Dense (Submodule.span 𝕜 (Set.range f) : Set E))
    {x y : E} (h : ∀ i, ⟪f i, x⟫_𝕜 = ⟪f i, y⟫_𝕜) :
    x = y :=
  ext_inner_of_total f hf fun i => by rw [← inner_conj_symm, h, inner_conj_symm]

lemma total_in_submodule {V : Submodule 𝕜 E} (f : ι → V)
    (hf : V ≤ (Submodule.span 𝕜 (Set.range (fun i => (f i : E)))).topologicalClosure) :
    Dense (Submodule.span 𝕜 (Set.range f) : Set V) := by
  rw [Topology.IsInducing.subtypeVal.dense_iff]
  intro x
  change _ ∈ closure (Submodule.map V.subtype (Submodule.span 𝕜 (Set.range f)) : Set E)
  rw [Submodule.map_span, ← Set.range_comp]
  exact hf x.property

end OAI.Analysis.Langlands

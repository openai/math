module

public import OAI.NumberTheory.Langlands.Blocks.ArchIndLower
public import OAI.NumberTheory.Langlands.HilbRepTensor

/-! # Induction from a family of representations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Blocks

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}
  {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

/-- Lower induction from a tensor product. -/
abbrev parInd (τ : ∀ i, HilbRep (MGL (s.size i) K)) : HilbRep (MGL n K) :=
  s.lowerInd (HilbRep.tensor τ)

end OAI.NumberTheory.Langlands.Blocks

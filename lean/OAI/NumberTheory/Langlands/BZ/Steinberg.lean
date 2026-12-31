module

public import OAI.NumberTheory.Langlands.BZ.Char
public import OAI.NumberTheory.Langlands.BZ.Blocks

/-!
# Steinberg for GL₂

The single Steinberg segment and its irreducible representation for GL₂.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable (K : Type) [NontriviallyNormedField K]

/-- The centered untwisted length-two segment for the trivial character. -/
@[instance_reducible]
def stSeg : Seg K := ⟨(UPCusp.triv K).toLetter, 1⟩

@[simp] lemma rank_stSeg : (stSeg K).rank = 2 := rfl

variable [LocalFld K] [IsUltrametricDist K]

/-- Steinberg of GL₂. -/
@[instance_reducible]
def st₂ : Irr K := (stSeg K).st

@[simp] lemma rank_st₂ : (st₂ K).rank = 2 := rfl

end OAI.NumberTheory.Langlands.BZ

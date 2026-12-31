module

public import Mathlib.Data.Matrix.Mul

/-!
# Primitive (unimodular) vectors
-/

@[expose] public section
noncomputable section

namespace OAI.LinearAlgebra.Langlands

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]

/-- Primitive/unimodular vector: there exists a dual vector pairing to 1. -/
def PrimitiveVec (x : ι → R) : Prop := ∃ y, x ⬝ᵥ y = 1

lemma PrimitiveVec.surjective {x : ι → R} (h : PrimitiveVec x) :
    Function.Surjective (x ⬝ᵥ ·) := by
  obtain ⟨y, hy⟩ := h
  intro r
  exact ⟨r • y, by simp [dotProduct_smul, hy]⟩

lemma PrimitiveVec.map {x : ι → R} (h : PrimitiveVec x) (f : R →+* S) :
    PrimitiveVec (fun i ↦ f (x i)) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨fun i ↦ f (y i), ?_⟩
  simpa [dotProduct] using congrArg f hy

end OAI.LinearAlgebra.Langlands

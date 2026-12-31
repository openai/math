module

public import OAI.AlgebraicGeometry.Langlands.TateAlg.Tate

/-!
# Strict affinoid algebras
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands

/-- Strict affinoid Banach algebra over a non-trivially valued field.
No normalization on the norm beyond being an ultrametric
`NormedAlgebra` norm.
-/
class Affinoid (K A : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] : Prop where
  presentation :
    ∃ (n : ℕ) (f : TateAlg (Fin n) K →ₐ[K] A), Continuous f ∧ Function.Surjective f

namespace Affinoid

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B]

lemma of_surjective [Affinoid K A] (f : A →ₐ[K] B) (hf : Continuous f)
    (hs : Function.Surjective f) : Affinoid K B := by
  obtain ⟨n, g, hg, h⟩ := Affinoid.presentation (K := K) (A := A)
  exact ⟨n, f.comp g, hf.comp hg, hs.comp h⟩

lemma tateFin (n : ℕ) : Affinoid K (TateAlg (Fin n) K) :=
  ⟨n, .id _ _, continuous_id, Function.surjective_id⟩

end Affinoid
end OAI.AlgebraicGeometry.Langlands

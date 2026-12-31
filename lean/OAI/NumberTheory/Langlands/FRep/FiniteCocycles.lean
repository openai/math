module

public import OAI.NumberTheory.Langlands.FRep.BaseChange

/-!
# Finite-coefficient criterion for cocycles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {E : Type} [NontriviallyNormedField E]
    (L : Type) [NormedField L] [NormedAlgebra E L]
    {G : Type} [Group G] [TopologicalSpace G]
    (X : FRep E G)

/-- Criterion guaranteeing first cohomology commutes with extension of scalars to L.
See also `IsContinuous.finiteCocycles` (`FiniteCocyclesBaire`). -/
def FiniteCocycles : Prop :=
  ∀ c : (X.baseChange L).Z1, ∃ S : Submodule E (L ⊗[E] X),
    FiniteDimensional E S ∧ ∀ g, (c g : L ⊗[E] X) ∈ S

lemma finiteCocycles_of_finite [FiniteDimensional E L] : X.FiniteCocycles L :=
  fun _ => ⟨⊤, by infer_instance, fun _ => True.intro⟩

end OAI.NumberTheory.Langlands.FRep

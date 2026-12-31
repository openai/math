module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.NumberTheory.Langlands.LocalFieldDegree

/-!
# Unramified local representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {k : Type} [Field k]

/-- The inertia group acts trivially. -/
def Unramified (X : FRep k (AbsGal K)) : Prop :=
  ∀ g ∈ AbsGal.inertia K, X.ρ g = 1

end OAI.NumberTheory.Langlands.FRep

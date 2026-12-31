module

public import OAI.NumberTheory.Langlands.IsBCTensor

/-!
# Change of scalars along a ring hom

An implementation-independent choice of a module realizing base change.
The explicit ring hom is convenient when `Algebra` structures aren't natural
or there are many competing ones, e.g. on fibers.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {R S : Type} [CommRing R] [CommRing S]

/-- Data presenting the base change of a module. -/
structure ChangeData (σ : R →+* S) (M : Type) [AddCommGroup M] [Module R M] where
  carrier : Type
  [add : AddCommGroup carrier]
  [mod : Module S carrier]
  map : M →ₛₗ[σ] carrier
  isBC : IsBC map

noncomputable section

variable (σ : R →+* S) (M : Type) [AddCommGroup M] [Module R M]

lemma nonempty_changeData : Nonempty (ChangeData σ M) := by
  let := σ.toAlgebra
  exact ⟨⟨_, _, isBC_extendSL R S M⟩⟩

/-- A choice of base change. -/
def changeData : ChangeData σ M :=
  Classical.choice (nonempty_changeData σ M)

/-- Extension of scalars. -/
def Change := (changeData σ M).carrier

instance : AddCommGroup (Change σ M) := (changeData σ M).add

instance : Module S (Change σ M) := (changeData σ M).mod

/-- The canonical map to the scalar extension. -/
def toChange : M →ₛₗ[σ] Change σ M := (changeData σ M).map

lemma isBC_toChange : IsBC (toChange σ M) := (changeData σ M).isBC

end

end OAI.NumberTheory.Langlands

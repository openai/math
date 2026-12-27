module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CanonicalImpl.CanonicalImpl

/-!
# Existence of places data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace Places

theorem nonempty (K : Type) [Field K] [NumberField K] : Nonempty (Places K) := by
  exact CanonicalImpl.nonempty K

/-- A default choice of places data.
Do not specialize at ℚ (we have a distinguished instance).
Under the hood this is a `Classical.choice`; in particular no reduction to
specific models is relied on. -/
@[instance_reducible]
def canonical (K : Type) [Field K] [NumberField K] : Places K :=
  Classical.choice (nonempty K)

end Places

instance {k L : Type} [Field k] [Field L] [Algebra k L]
    (E : IntermediateField k L) [NumberField E] : Places E :=
  Places.canonical E

end OAI.NumberTheory.BirchSwinnertonDyer.BSD

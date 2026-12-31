module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize

/-!
# Existence results for arithmetic limits

API of the existence part of `amb:limits`. We only need the components to be
`Compatible` (ordinary slope-convolution), not `Ambient` or `Full`.

Also, *every* limit has certain properties, e.g. torsion completeness. These
are in other API modules, and users with just those assumptions (and no
LimitsAPI) can work over abstract limits.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open Cardinal

/-- Range of size bounds for a limit arithmetic. -/
def SizeProfile {I : Type} (R : I → Arith) (S : Arith) : Prop :=
  ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (∀ i, (R i).SizeLE κ) → S.SizeLE (κ ^ #I)

class LimitsAPI : Prop where
  /-- An unrestricted limit -/
  wide {I : Type} (U : UFrame I) (R : I → Arith) [U.CI] [∀ i, Compatible (R i)] :
    ∃ (L : Arith) (_ : ALim U R (Map.id L)), Compatible L ∧ Complete L ∧ SizeProfile R L
  /-- A trimmed limit -/
  trim {I : Type} (U : UFrame I) (R : I → Arith) [U.CI] [∀ i, Compatible (R i)] :
    ∃ (T L : Arith) (s : Map T L) (_ : ALim U R s),
      Full T ∧ Trimmed T ∧ Compatible L ∧ Complete L ∧ SizeProfile R T ∧ SizeProfile R L

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

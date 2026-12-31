module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrescribedAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Gain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit

/-!
# Prescribed assembly with a passenger

Interface allowing inclusion of any persistent extra property.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

def Passenger (Q : Arith → Prop) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {R : I → Arith}
    [∀ i, (R i).Full] [∀ i, (R i).Trimmed]
    {S : Arith} [S.Full] [S.Trimmed] (_ : Arith.Passage U R S),
    (∀ i, Q (R i)) → Q S

def AssemblyAPI : Prop :=
  ∀ Q, FieldGain Q → Passenger Q →
    ∃ D : ℝ → ℕ, ∀ s : OC.Scale, ∃ κ : Cardinal.{0}, ∀ Λ ≥ κ, Arith.LargeCard Λ →
      ∃ B : Base, B.R.Ambient ∧ B.R.EC Λ ∧ B.R.SeparatesAbove D ∧ B.Regular ∧
        Nonempty (OC.Realization s B) ∧ Q B.R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The ultracone input to EC
-/

@[expose] public section

noncomputable section

open Set Function

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter

/-- Cone in the class of trimmed full systems with deck. -/
class UltraConeAPI : Prop where
  cone {I : Type} (U : Ultrafilter I) (ci : ∃ d : I → ℕ, Tendsto d U.toFilter atTop)
      (R : I → Arith) [∀ i, Full (R i)] [∀ i, Trimmed (R i)] (a : ∀ i, Deck (R i)) :
    ∃ S : Arith, Full S ∧ Trimmed S ∧
      ∃ (b : Deck S) (f : (∀ i, (R i).Token) → S.Token),
        (∀ x y, (∀ᶠ i in U.toFilter, x i = y i) → f x = f y) ∧
        ∀ (T : Arith) [Full T] [Trimmed T] (c : Deck T)
          (p : I → Prop), (∀ᶠ i in U.toFilter, p i) →
          ∀ m : ∀ i, p i → Map T (R i), (∀ i h, (m i h).Strong) →
            (∀ i h, (m i h).Decked c (a i)) →
            ∃ n : Map T S, n.Strong ∧ n.Decked c b ∧ ∀ t x,
              (∀ᶠ i in U.toFilter, ∀ h, (m i h).token t = x i) → n.token t = f x

  returns {R : Arith} {Λ} (lg : LargeCard Λ) (a : Deck R)
    (h : ∀ (S : Arith) [Full S] [Trimmed S] (b : Deck S), S.SizeLE Λ →
      ∀ m : Map R S, m.Strong → m.Decked a b → Nonempty (ReturnFilter m Λ.ord.cof)) :
    ∀ (S : Arith) [Full S] [Trimmed S], S.SizeLE Λ →
      ∀ m : Map R S, m.Strong → Nonempty (ReturnFilter m Λ.ord.cof)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

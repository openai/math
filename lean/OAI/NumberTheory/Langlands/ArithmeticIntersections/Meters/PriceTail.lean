module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi.Lower.Tail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GaugeExact

/-!
# Uniform exponential quantile pairing
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Probability.Langlands

open _root_.MeasureTheory Real Set

variable {X : Type} [Finite X] [Nonempty X]

theorem expPair_quantile (Y : X → ℝ) (hY : ∀ i, 0 ≤ Y i) :
    let μ := Psi.Lower.law' (fun _ => 1 / (Nat.card X : ℝ)) Y
    expPair Y = ∫ r in Ioo 0 1, quantile μ r * -log (1-r) := by
  let := Fintype.ofFinite X
  let p (_ : X) := 1 / (Nat.card X : ℝ)
  have hp : ∑ᶠ i, p i = 1 := by
    rw [finsum_eq_sum_of_fintype]
    simp [p,Nat.card_eq_fintype_card,Fintype.card_ne_zero]
  have h := (Psi.Lower.payoff Y (fun _ => by dsimp [p]; positivity) hp hY).2.2
  have ht : tail Y = Psi.tail p Y := by
    ext t
    rw [tail,Psi.tail,favg_eq,Finset.sum_div,finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [p, Nat.card_eq_fintype_card]; split <;> simp
  dsimp only
  rw [expPair, ht, integral_Ici_eq_integral_Ioi]
  exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

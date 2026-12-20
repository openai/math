module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Aggregate

/-!
# Substitution and balancing of score-indexed coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

variable {m p : ℕ} {I J : Type} [Fintype I] [Fintype J]

/-- The same two guarantees follow the coefficients all the way up to
the public cut: exact weighted sum, and two-phase balance. -/
structure Contract (c : Scale) (mass : ℕ) (score : I → Score m p)
    (f : I → ℚ) (x : ℚ) : Prop where
  total : ∑ i, 2 ^ (score i).exp.val * f i = x
  balance : Twin c mass (fun i => (score i).meter)
    (fun i => 2 ^ (score i).exp.val * f i)

namespace Contract

variable {c : Scale} {mass mass' : ℕ} {score : I → Score m p}

/-- Multiply expansions. Tuple indexing, summed score; masses add. -/
lemma pi [DecidableEq J] {f : J → I → ℚ} {x : J → ℚ}
    (h : ∀ j, Contract c mass score (f j) (x j)) :
    Contract c (Nat.card J * mass)
      (fun a : J → I => aggregate (fun j => score (a j)))
      (fun a => ∏ j, f j (a j))
      (∏ j, x j) := by
  constructor
  · simp only [aggregate_power, ← Finset.prod_mul_distrib]
    simp only [← (h _).total]
    rw [Fintype.prod_sum]
  · simpa only [aggregate_power, aggregate_meter, ← Finset.prod_mul_distrib,
      Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      Twin.pi (fun j => (h j).balance)

/-- Add expansions with common index set and scoring. Charge also for
the log summation length. -/
lemma sum {f : J → I → ℚ} {x : J → ℚ}
    (h : ∀ j, Contract c mass score (f j) (x j))
    (le : Nat.clog 2 (Nat.card J) + mass ≤ mass') :
    Contract c mass' score (fun i => ∑ j, f j i) (∑ j, x j) := by
  constructor
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [(h _).total]
  · simp only [Finset.mul_sum]
    exact Twin.sum (fun j => (h j).balance) le

variable {f : I → ℚ} {x : ℚ}

lemma sign (h : Contract c mass score f x) (s : SignType) :
    Contract c mass score (fun i => s * f i) (s * x) := by
  constructor
  · rw [← h.total, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp_rw [mul_left_comm (2 ^ (_ : ℤ)) (s : ℚ)]
    have g := Coeff.sign s
    simpa only [zero_add] using h.balance.scalar g.bound (by simpa using Ent.whole g.whole)

/-- Push onto the scores, grouping coefficients with no further mass charge. -/
lemma push (h : Contract c mass score f x) :
    Contract c mass id
      (fun k => ∑ i, if score i = k then f i else 0) x := by
  constructor
  · rw [← h.total]
    simp only [Finset.mul_sum, mul_ite, mul_zero, id_eq]
    rw [Finset.sum_comm]
    simp
  · apply h.balance.transfer; intro t
    simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, mul_zero, ite_mul, zero_mul, id_eq]
    rw [Finset.sum_comm]
    simp

end Contract
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

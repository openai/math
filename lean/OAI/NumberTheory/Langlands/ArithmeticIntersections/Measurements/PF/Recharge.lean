module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MarketPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Additivity on independent products of supporting packs

Aftermath of measurements:P:thm.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

variable {N L K : Type} [Finite L] [Finite K]

namespace Samples

/-- Total losses paid for by a single constant. -/
structure Recharged (S : Samples N) (x : S.Pack L) : Prop where
  fin : S.price x < ⊤
  losses : ∃ c : ℝ, ∀ E : Finset Nat.Primes, E.card * S.price x ≤ (∑ p ∈ E, S.av p x) + c

variable {S : Samples N}

lemma Recharged.prod {x : S.Pack L} {y : S.Pack K}
    (hx : S.Recharged x) (hy : S.Recharged y) :
    let z := S.pull Prod.fst x * S.pull Prod.snd y
    S.price z = S.price x + S.price y ∧ S.Recharged z := by
  intro z
  have h (p) : S.av p z = S.av p x + S.av p y :=
    S.av_prod p ((S.av_le_price ..).trans_lt hx.fin).ne ((S.av_le_price ..).trans_lt hy.fin).ne
  obtain ⟨a, ha⟩ := hx.losses
  obtain ⟨b, hb⟩ := hy.losses
  have cost (E : Finset Nat.Primes) :
      E.card * (S.price x + S.price y) ≤ (∑ p ∈ E, S.av p z) + ((a + b : ℝ) : EReal) := by
    simp only [h]
    rw [← EReal.nsmul_eq_mul, smul_add, EReal.nsmul_eq_mul, EReal.nsmul_eq_mul,
      Finset.sum_add_distrib, EReal.coe_add, add_add_add_comm]
    exact add_le_add (ha E) (hb E)
  have eq : S.price z = S.price x + S.price y := by
    refine le_antisymm (S.price_prod_le x y) (of_many (c := a+b) Set.infinite_univ fun E _ _ => ?_)
    exact (cost E).trans (add_le_add (S.sum_av_le ..) le_rfl)
  rw [← eq] at cost
  exact ⟨eq, eq.trans_lt (EReal.add_lt_top hx.fin.ne hy.fin.ne), a+b, cost⟩

end Samples

open Arith

lemma Wide.Batch.Comparison.recharged [VerticalSystem] [Nontrivial N]
    {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}
    {T : Station X} {b : Wide.Batch N L} {x : Play B N L}
    (h : b.Comparison T x) :
    T.samples.Recharged (b.here T x) :=
  ⟨h.price_lt, h.losses⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

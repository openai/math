module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.PackingBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PackedSeeds
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-!
# Price for stacking

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds Seating OAI.NumberTheory.Transcendence.Schanuel.Circuit Nonstandard

namespace Packing

lemma stacked [Digit] {P : SeedTable} {I : Type} [Finite I]
    {X : I → Type} [∀ i, Alphabet (X i)]
    {d : ∀ i, SeedPreparation P (X i)} {q : SeedPreparation P (∀ i, X i)}
    (h : Stacked d q)
    {L : ℝ} (hd : ∀ i, weight (d i).recipe ≤ L) :
    weight q.recipe ≤ 18 + Nat.card I * (L + 8) := by
  induction h with
  | idle =>
    rw [SeedPreparation.recipe_single, Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
    exact (single le_rfl).trans (by norm_num)
  | @split I _ _ _ _ d i b _ ih =>
    specialize ih (fun j => hd j)
    have c : Nat.card I = Nat.card {j // j ≠ i} + 1 := by
      let := Fintype.ofFinite I
      simp only [Nat.card_eq_fintype_card]
      simpa [add_comm] using Fintype.sum_eq_add_sum_subtype_ne (fun _ => (1 : ℕ)) i
    rw [SeedPreparation.recipe_relabel,SeedPreparation.recipe_prod,c,Nat.cast_add,Nat.cast_one]
    apply (relabel _).trans
    linarith [hd i, prod (d i).recipe b.recipe]

def stackBound (T J t : ℝ) (N : ℕ) : ℝ :=
  let L := 64 + 2*(J+(J+T)) + J/t + (J+T)/t
  (18 + (N + 2*N) * (L + 8)) + 1

@[fun_prop] lemma stackBound_budgeted :
    Budgeted fun x : ℝ × ℝ × ℝ × ℕ => stackBound x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold stackBound; fun_prop (disch := positivity)

lemma packed [Digit] [OperatorBounds] [Stabilize.{1,1}] {I : Unit → Type} [∀ i, Finite (I i)]
    {T J : ℝ} (hT : 0 ≤ T) (hJ : 0 ≤ J)
    {N : ℕ} {t : unitInterval} {b : Recipe} (h : Basket.Packed I T J N t b) :
    weight b ≤ stackBound T J t N := by
  obtain ⟨p,_⟩ := empty_fit (R := fun (_ : Unit) _ => Unit) N (fun _ => inferInstance)
  have reset : p.Reset (p.src I) :=
    ⟨.refl _, fun _ _ => (run_id _).symm⟩
  obtain ⟨_, ⟨_, q, _, s, rfl⟩, rfl, -⟩ := h _ p reset
  have c : (Nat.card (Seats Unit N) : ℝ) = N + 2*N := by
    simp [Seats,Nat.card_eq_fintype_card]
  rw [SeedPreparation.recipe_relabel]
  dsimp only [stackBound]
  rw [← c]
  refine (relabel _).trans (add_le_add_left (stacked s ?_) _)
  rintro (z | z)
  · exact torch (Plan.serial z) t hJ (add_nonneg hJ hT)
  · have := (p.src I).alpha (.inr z)
    rw [Basket.pick,SeedPreparation.recipe_single]
    have := div_nonneg hJ t.2.1
    have := div_nonneg (add_nonneg hJ hT) t.2.1
    split <;> apply (single (by positivity)).trans <;> linarith

end Packing
end OAI.AlgebraicGeometry.ZilberPink.Lengths

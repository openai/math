module

public import OAI.NumberTheory.Langlands.Bose.Space
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison

/-!
# Fresh slots

For the exact energy formula one needs a comparison with a residue price in
which the labels split into independent uniforms on a finite field. This is
obtained by reduction in the thermal case; in the generic case by composing
with thermal comparison. We package the requirement at the single-price level.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

variable {K L ι : Type} [Field K]

/-- A slot for a family of observables.

A common coefficient ring maps both into K and into k, with a price
comparison. In k the labels are fresh: fields of independent uniform
values (plus arbitrary complementary data).
-/
inductive Fresh (p : Price Space K) (τ : Tariff K) (q : ℕ)
    (y : ι → L → K) : Prop where
  | empty [IsEmpty ι]
  | slot {R k C : Type} [CommRing R] [Field k] [Finite k]
      (f : R →+* K) (g : R →+* k) (r : Price Space k)
      (hr : r.MetricLaw .trivial)
      (hq : Nat.card k = q)
      (int : ∀ a, τ.abs (f a) ≤ 1)
      (compare : ∀ {α} [Finite α] (A : Format Space α) (v : α → R),
        r.eval A (g ∘ v) ≤ p.eval A (f ∘ v))
      (e : L ≃ C × (ι → k))
      (lift : ∀ i l, ∃ a, f a = y i l ∧ g a = (e l).2 i)

theorem Fresh.abs_le {p : Price Space K} {τ q} {y : ι → L → K}
    (h : Fresh p τ q y) (i : ι) (l : L) : τ.abs (y i l) ≤ 1 := by
  cases h with
  | empty => exact isEmptyElim i
  | slot _ _ _ _ _ hi _ _ hl =>
      obtain ⟨a,ha,-⟩ := hl i l
      rw [← ha]
      exact hi _

class FreshAPI : Prop where
  residue : ∀ {K} [Field K] {p : Price Space K} {τ}, p.MetricLaw τ → τ.side = 0 →
    ∀ {R k κ : Type} [CommRing R] [Field k] [Finite k] [Field κ]
    (f : R →+* K) (g : R →+* κ) (j : k →+* κ),
    (∀ a, τ.abs (f a) ≤ 1) → (∀ a, g a = 0 ↔ τ.abs (f a) < 1) →
    ∀ {ι L C : Type} [Nonempty L] {y : ι → L → K} (e : L ≃ C × (ι → k)),
    (∀ i l, ∃ a, f a = y i l ∧ g a = j ((e l).2 i)) →
    Fresh p τ (Nat.card k) y
  generic : ∀ {K k E} [Field K] [Field k] [Field E]
    {p : Price Space K} {r : Price Space k} {τ : Tariff k}, τ.side = 0 →
    ∀ (f : E →+* K) (g : E →+* k), r.DominatedBy (p.over f) g τ →
    ∀ {ι L q} (y : ι → L → E), Fresh r τ q (fun i l => g (y i l)) →
    Fresh p .trivial q (fun i l => f (y i l))

end OAI.NumberTheory.Langlands.Bose

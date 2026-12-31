module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Spend
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash.Purse
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash.Peak
import OAI.NumberTheory.Langlands.BlochKato.Price.Charge.Till
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash.Reprint
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Tender

/-!
# Scalar solver
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}

open Sheet
namespace Cash

local notation "P" => (p : Set I)
local notation "C" => model k P


lemma stack_price (D : Room k P) (hp : p.Nonempty) {m} (x : Fin m → k) :
    value D (∑ i, coin D.toPre (x i)) = fee (D.width p) x := by
  rw [value, D.charge.ofBill_sum hp]
  simp only [coin_room]
  rfl

lemma packed (d : (C).Doc Unit) :
    purse.has d ↔ ∃ (m : ℕ) (x : Fin m → k), d = (C).bill (diag p x) := by
  simp only [diag_bill]
  rfl

theorem scalar (api : KioskAPI) : ScalarAPI := by
  refine ⟨?_, by intros; exact zero_room⟩
  intro k I _ _ p hp w hw hw'
  obtain ⟨h, e, g⟩ := pay (k := k) api hp hw hw'
  let A : Room k (p : Set I) := ⟨_, h, ground h g⟩
  have wA : A.width p = w := e
  let stack {m} (x : Fin m → k) := A.toPre.bill (diag p x)
  have cost {m} (x : Fin m → k) : value A (stack x) = fee w x := by
    rw [← wA]
    change value A ((model ..).bill _) = _
    rw [diag_bill]
    exact stack_price A hp x
  have eq (t : Test k I) : diagonal p w t = spend A purse t := by
    funext n
    ext r
    constructor
    · rintro ⟨m, l, x, y, s, pos, c⟩
      refine ⟨stack x, stack y, (packed _).2 ⟨_, x, rfl⟩, (packed _).2 ⟨_, y, rfl⟩, ?_, ?_, ?_⟩
      · exact (match_bill ..).mpr ((delivery_iff ..).mpr s)
      · rwa [cost]
      · rwa [cost, cost]
    · rintro ⟨a, b, f, g, s, pos, c⟩
      obtain ⟨m, x, rfl⟩ := (packed _).mp f
      obtain ⟨l, y, rfl⟩ := (packed _).mp g
      exact ⟨m, l, x, y, (delivery_iff ..).mp ((match_bill ..).mp s),
        by rw [← cost]; exact pos, by rw [← cost, ← cost]; exact c⟩
  refine ⟨A, purse, wA, eq, ?_⟩
  intro D wD t n
  rw [← eq]
  rintro r ⟨m, l, x, y, s, pos, c⟩
  have price {m} (x : Fin m → k) :
      value D (D.toPre.bill (print D.toPre (diag p x))) = fee w x := by
    rw [print_diag, stack_price D hp, wD]
  have h' := print_match D.toPre ((match_bill ..).mpr ((delivery_iff ..).mpr s))
  exact ⟨_, _, trivial, trivial, h', by rwa [price], by rwa [price, price]⟩

end Cash

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

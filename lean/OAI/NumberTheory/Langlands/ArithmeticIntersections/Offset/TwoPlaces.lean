module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.Frame

/-!
# Fixed places for offset descent
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open scoped Ac
open Arith

variable {R : Arith}

def prime : Bool → Nat.Primes
  | false => ⟨2, by decide⟩
  | true => ⟨3, by decide⟩

theorem ne : prime false ≠ prime true := by
  intro h
  exact (by decide : (2:ℕ) ≠ 3) (congrArg Subtype.val h)

abbrev places (P : PrimePlaces R) (i : Bool) := P.place (prime i)

theorem away (p : Nat.Primes) : ∃ i, prime i ≠ p := by
  by_cases h : prime false = p
  · subst p; exact ⟨true, ne.symm⟩
  · exact ⟨false, h⟩

theorem cp {P : PrimePlaces R} (h : P.Valid) :
    (places P false).Coprime (places P true) := h.coprime trivial trivial ne

open Filter

theorem large (w x : ℝ) : ∀ᶠ a in atTop, x < w + a :=
  (eventually_gt_atTop (x-w)).mono fun _ ha => sub_lt_iff_lt_add'.mp ha

theorem large_prop (w : ℝ) {p : ℝ → Prop} (h : ∀ᶠ x in atTop, p x) :
    ∀ᶠ a in atTop, p (w+a) := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp h
  exact (large w x).mono fun _ ha => hx _ ha.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

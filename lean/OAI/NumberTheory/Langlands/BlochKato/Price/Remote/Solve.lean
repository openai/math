module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Remote.API
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Window
import OAI.NumberTheory.Langlands.BlochKato.Price.KioskClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Upper
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Packing
import OAI.NumberTheory.Langlands.BlochKato.Price.Soft

/-!
# Separation with width and trade

`Basin` already knows how to sell all products of generators. Since it isn't
itself required to be multiplicatively closed, to get a `Window` we take the
double polar of those products. Here a product has bill `gen n x`, price
`value C x`. We use the semantic preorder `Can` to carry the trade rule
through to the solution.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Remote

open Counter
open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
variable {s : Set I} {p : Finset I}

private lemma window
    {φ : Profile k I} {t : Test k I} {w : ℝ}
    {C : Room k (p : Set I)} {D : Pre (o k) k (p : Set I)} {ext z green}
    (B : Basin φ t w C D ext z green) :
    ∃ sell, Window C (Wallet.all _) t D ext z (φ t) w sell ∧
      ∀ x y, Can green x y → Can sell x y := by
  let gen (n : ℕ) x := D.bill (D.eval t.Q z)^n * push ext x
  let mult r d := ∀ n x, green (gen n x * r) (value C x * d)
  let sell x a := ∀ r d, mult r d → green (x * r) (a * d)
  have pos (r d) (h : mult r d) : 0 ≤ d := by
    simpa only [map_one, one_mul] using B.nn (h 0 1)
  have unit : mult 1 1 := by
    intro n x
    rw [mul_one, mul_one]
    exact B.generators n x
  have sold (n x) : sell (gen n x) (value C x) := fun _ _ h => h n x
  have valid {x a} (h : sell x a) : green x a := by
    simpa only [mul_one] using h 1 1 unit
  have nn {x a} (h : sell x a) : 0 ≤ a := B.nn (valid h)
  refine ⟨sell, ⟨B.width, nn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y a b h k r d l
    rw [mul_assoc, mul_assoc]
    apply h
    intro n v
    rw [mul_left_comm, mul_left_comm (value C v)]
    apply k
    intro m u
    have g : gen m u * gen n v = gen (m+n) (u*v) := by
      unfold gen
      rw [pow_add, map_mul, mul_mul_mul_comm]
    rw [← mul_assoc, g, ← mul_assoc, ← map_mul]
    apply l
  · intro x y a b h k r d l
    rw [add_mul, ← soft_mul_right B.width (pos r d l) (nn h) (nn k)]
    exact B.plus (h _ _ l) (k _ _ l)
  · intro x y a le k r d l
    exact B.drop (Pre.Doc.mul_mono le le_rfl) (k _ _ l)
  · intro r d l
    rw [zero_mul, zero_mul]
    exact B.zero
  · intro x _
    simpa only [gen, pow_zero, one_mul] using sold 0 x
  · intro n x _ b h
    exact B.target _ _ _ (valid h)
  · simpa only [gen, pow_one, map_one, mul_one] using sold 1 1
  · intro x y c z a h r d l
    rw [mul_assoc]
    apply c
    rw [← mul_assoc]
    exact h _ _ l

private lemma compare (hp : Active s p)
    (R : Room k s) (E : Room k (p : Set I)) (eq : E.width p = R.width p)
    (low : ∀ t : Test k I, t.On p → R.profile t ≤ 1 → E.profile t ≤ 1) :
    E.profile ≤ R.profile := by
  intro t
  by_cases ht : t.On p
  · have here : Active (↑p : Set I) p := ⟨hp.1, Set.Subset.refl _⟩
    rcases (E.width_nonneg here).eq_or_lt with e|e
    · exact (zero_same here hp e.symm (eq.symm.trans e.symm) ht).le
    by_contra! g
    obtain ⟨a, h, k⟩ := exists_between g
    obtain ⟨u, hu, l, f⟩ := E.packing_threshold here e ht ((R.profile_nn t).trans_lt h) k
    have win : 1 < R.profile u := by
      by_contra! le; exact l.not_ge (low u hu le)
    exact h.asymm (f R hp eq.symm win)
  rw [Room.profile, ite_eq_right ht]
  exact R.profile_nn t

public theorem solve : Solve := by
  intro k I _ _ s _ p hp R t ht w C D ext z green width B
  obtain ⟨sell, win, shift⟩ := window B
  obtain ⟨E, j, ⟨x, ⟨f, h⟩, a, b⟩, trade⟩ := win.close exchangeAPI ht (R.profile_nn t)
  let i : C.Hom E := ⟨f, fun _ => h _ trivial⟩
  refine ⟨E, ⟨i⟩, compare hp R E ((i.width subset_rfl).trans width) ?_, x, a, b⟩
  intro u hu low
  apply E.profile_le_of_eval hu zero_le_one
  intro v
  rw [one_mul]
  change E.charge.h _ ≤ E.charge.h _
  rw [← E.charge.ofBill_bill, ← E.charge.ofBill_bill]
  apply trade
  apply shift
  rw [push_bill, push_bill, j.bill_map_eval hu.1, j.bill_map_eval hu.2]
  exact B.trade hu low _

end OAI.NumberTheory.Langlands.BlochKato.Price.Remote

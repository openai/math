module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Window
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Sale
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Probe
import OAI.NumberTheory.Langlands.BlochKato.Price.Charge.Till

/-!
# No discount

Read an inequality on bills supplying the numerator at power n.
Every denominator-power generator reads as zero except those at power
n. We can charge the full cost (including unused generators!) to a
single powered denominator, by combining wallet elements via tag sum.
This gives a comparison of independent-column tables with a uniform
multiplicity. Absorb the multiplicity into the wallet on both sides.
Its price is positive so cancels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}
variable (C : Room k (p : Set I)) (W : Wallet C.toPre) (t : Test k I)
variable {D : Pre (o k) k (p : Set I)} (ext : C.toPre.Hom D) (z : ℕ → D.V)

def display (b : D.Doc Unit) (a : ℝ) :=
  ∃ (m : ℕ) (x : C.toPre.Doc Unit), W.has x ∧
    b = D.bill (D.eval t.Q z)^m * push ext x ∧ a = value C x

lemma display_book (hp : p.Nonempty) :
    Book (C.width p) (display C W t ext z) := by
  refine ⟨⟨C.width_nonneg ⟨hp, subset_rfl⟩, ?_⟩, fun _ _ _ l =>
    Pre.Doc.mul_mono le_rfl l, add_le_add, ?_⟩
  · rintro _ _ ⟨m, x, _, _, rfl⟩
    exact C.charge.ofBill_nn x
  · rintro _ _ _ _ ⟨m, x, h, rfl, rfl⟩ ⟨n, y, k, rfl, rfl⟩
    exact Sale.single ⟨m+n, x*y, W.times h k,
      by rw [pow_add, map_mul, mul_mul_mul_comm], (map_mul ..).symm⟩

lemma copies_price (hp : p.Nonempty) {r : ℕ} (hr : 0 < r) :
    0 < value C (Nat.cast r) := by
  have : Nonempty (p : Set I) := hp.to_set.to_subtype
  calc 0 < value C 1 := by rw [map_one]; exact one_pos
       _ ≤ _ := C.charge.ofBill_mono (by
          cases r with
          | zero => exact (Nat.lt_irrefl _ hr).elim
          | succ r =>
            rw [Nat.cast_succ]
            exact le_add_of_nonneg_left (Pre.Doc.zero_le _))

lemma reading_bound (hp : p.Nonempty) {n r} {read}
    (q : Reads C.toPre D ext z n r read t.Q)
    {b a} (lot : Lot (C.width p) (display C W t ext z) b a) :
    ∃ x, W.has x ∧ value C x = a ∧
      read b ≤ Nat.cast r * (deck C.toPre t.Q n * fan C.toPre _ x) := by
  induction lot with
  | zero => exact ⟨0, W.zero, map_zero _, by simp⟩
  | single offer =>
    obtain ⟨m, x, h, rfl, rfl⟩ := offer
    refine ⟨_, h, rfl, ?_⟩
    rw [q]
    have : Nonempty (p : Set I) := hp.to_set.to_subtype
    split
    · exact le_rfl
    exact Pre.Doc.zero_le _
  | plus _ _ i j =>
    obtain ⟨x, h, rfl, l⟩ := i
    obtain ⟨y, k, rfl, r⟩ := j
    exact ⟨_, W.plus h k, C.charge.ofBill_add hp x y,
      by rw [map_add, map_add, mul_add, mul_add]; exact add_le_add l r⟩

theorem renew (api : ExchangeAPI)
    (probe : ProbeAPI) : LowerAPI := by
  intro k I _ _ p hp C W t ht d hd floor
  obtain ⟨D, ext, z, reads⟩ := probe hp C.toPre t ht
  suffices Window C W t D ext z d (C.width p) (Sale (C.width p) (display C W t ext z)) by
    obtain ⟨_, _, success, -⟩ := this.close api ht hd
    exact ⟨_, success⟩
  have book := display_book C W t ext z hp
  refine ⟨C.width_nonneg ⟨hp, subset_rfl⟩, Sale.nn book.toStock, book.times, book.plus,
    Sale.drop, Sale.zero, ?_, ?_, ?_⟩
  · intro x h
    exact Sale.single ⟨0, x, h, by rw [pow_zero, one_mul], rfl⟩
  · rintro n y hy a ⟨b, l, lot⟩
    obtain ⟨r, read, pos, mono, pEq, qEq, -⟩ := reads n
    obtain ⟨x, hx, rfl, u⟩ := reading_bound C W t ext z hp qEq lot
    have v := (mono l).trans u
    rw [pEq, ite_eq_left rfl] at v
    have m : Match C.toPre t n (x * Nat.cast r) (y * Nat.cast r) := by
      rw [Match, map_mul, map_mul, map_natCast, ← mul_assoc, ← mul_assoc, mul_comm _ (Nat.cast r),
        mul_comm (deck C.toPre t.Q n * _)]
      exact v
    have due := floor n _ _ (W.times hx (W.nat _)) (W.times hy (W.nat _)) m
    rw [map_mul, map_mul, ← mul_assoc] at due
    exact le_of_mul_le_mul_right due (copies_price C hp pos)
  · exact Sale.single ⟨1, 1, W.one, by simp, (map_one _).symm⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

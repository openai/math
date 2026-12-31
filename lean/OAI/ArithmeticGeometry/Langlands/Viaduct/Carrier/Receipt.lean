module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Trade.Book.Auction
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Window

/-!
# Modification book
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


open Trade
variable [Coherent R] {P : PrimePlaces R} {k : ℕ}

structure Lot (V T : R.Bundle) [Coherent R] (k : ℕ) where
  d : ℝ
  pos : 0 < d
  f : Stair V.Cut k
  g : Stair T.Cut k

instance : Inhabited (Lot V T k) := ⟨⟨1, one_pos, default, default⟩⟩

def Lot.bill (q : Lot V T k) (p : Nat.Primes) : Bill := ⟨p,q.d,q.pos⟩

def Stamp.ticket (m : Stamp R) (q : Lot V T k) (p : Nat.Primes) : Trade V T :=
  ⟨2*k*q.d, m.gain (q.bill p) q.f, m.gain (q.bill p) q.g,
    m.gain (q.bill p) (q.f.tensor (team V T) q.g)⟩

namespace Stamp.Sound

open NumberTheory.Langlands

variable {m : Stamp R} (h : m.Sound P) (hp : P.Valid) (hk : 0 < k)
include h hp hk

lemma bot (b : Bill) (f : Stair V.Cut k) : m.gain b f ⊥ = 0 := by
  refine le_antisymm ?_ ?_
  · simpa [meet_bot hp,rk_bot] using h.upper hk b f ⊥
  · simpa [rk_bot] using h.lower hk b f ⊥

lemma jump (s : Finset Nat.Primes) (b : Nat.Primes → Bill) (f : Nat.Primes → Stair V.Cut k) :
    Jump (m.gains s b f) (∑ p ∈ s, 2*k*(b p).d) where
  nn := Finset.sum_nonneg fun p _ => mul_nonneg (by positivity) (b p).pos.le
  bot := Finset.sum_eq_zero (fun _ _ => h.bot hp hk _ _)
  lip x y := by
    rw [Stamp.gains, Stamp.gains, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun p _ => ?_)
    apply (h.lip hk _ _ _ _).trans
    refine (mul_le_mul_of_nonneg_left (split_le hp _ (mul_nonneg (Nat.cast_nonneg _)
      (b p).pos.le) x y) zero_le_two).trans ?_
    rw [← mul_assoc, ← mul_assoc]

lemma ok (s : Finset Nat.Primes) (q : Nat.Primes → Lot V T k) :
    OK (∑ p ∈ s, m.ticket (q p) p) := by
  let f (p : Nat.Primes) := (q p).f
  let g (p : Nat.Primes) := (q p).g
  let F (p) := (f p).tensor (team V T) (g p)
  let b (p) := (q p).bill p
  have fresh : Fresh s b := Set.injOn_id _
  have hleft : ∑ p ∈ s, left (m.ticket (q p) p) = m.gains s b f := by
    funext x
    rw [Finset.sum_apply]
    rfl
  have hright : ∑ p ∈ s, right (m.ticket (q p) p) = m.gains s b g := by
    funext x
    rw [Finset.sum_apply]
    rfl
  have hwhole : ∑ p ∈ s, whole (m.ticket (q p) p) = m.gains s b F := by
    funext x
    rw [Finset.sum_apply]
    rfl
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  all_goals simp only [map_sum,hleft,hright,hwhole]
  · exact h.jump hp hk s b f
  · exact h.jump hp hk s b g
  · exact h.venue hk fresh f
  · exact h.venue hk fresh g
  · exact h.accepts hk fresh f g

def book (V T : R.Bundle) : Book Nat.Primes V T where
  lists s g := ∃ q : Nat.Primes → Lot V T k, g = ∑ p ∈ s, m.ticket (q p) p
  ok := by
    rintro s g ⟨q,rfl⟩
    exact h.ok hp hk s q
  empty := ⟨default,by simp⟩
  add := by
    rintro s t g f ⟨q,rfl⟩ ⟨r,rfl⟩ hd
    refine ⟨fun p => if p ∈ s then q p else r p, ?_⟩
    rw [Finset.sum_union hd]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun p hp => by dsimp only; rw [ite_eq_left hp]
    · exact Finset.sum_congr rfl fun p hp => by dsimp only; rw [ite_eq_right (fun x => Finset.disjoint_left.mp hd x hp)]

end Stamp.Sound

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

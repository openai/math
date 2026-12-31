module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Powers with bounded delay

Power membership tests indexed by degree and loss (delay).
Allowing **bounded** loss, independently of degree, gives an additive
subgroup by the binomial theorem.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.RadAux

/-- A multiplication table with degree and delay. -/
structure Delay (R : Type*) [CommRing R] where
  entry : (n : ℕ) → 0 < n → ℕ → AddSubgroup R
  mono {n : ℕ} {hn : 0 < n} {i j : ℕ} :
    i ≤ j → entry n hn i ≤ entry n hn j
  mul {m n : ℕ} {hm : 0 < m} {hn : 0 < n} {i j : ℕ} {x y : R} :
    x ∈ entry m hm i → y ∈ entry n hn j →
    x * y ∈ entry (m+n) (Nat.add_pos_left hm _) (i+j)

namespace Delay

variable {R : Type*} [CommRing R] (D : Delay R)

/-- Powers pass with bounded delay. -/
def Bounded (x : R) : Prop :=
  ∃ i : ℕ, ∀ (n : ℕ) (hn : 0 < n), x ^ n ∈ D.entry n hn i

variable {D} {x y : R}

theorem Bounded.neg (h : D.Bounded x) : D.Bounded (-x) := by
  obtain ⟨i,h⟩ := h
  refine ⟨i,fun n hn => ?_⟩
  rcases Nat.even_or_odd n with p|p
  · rw [p.neg_pow]; exact h n hn
  · rw [p.neg_pow]; exact neg_mem (h n hn)

theorem Bounded.add (hx : D.Bounded x) (hy : D.Bounded y) : D.Bounded (x+y) := by
  obtain ⟨i,hx⟩ := hx
  obtain ⟨j,hy⟩ := hy
  refine ⟨i+j,fun n hn => ?_⟩
  rw [add_pow]
  apply sum_mem
  intro m hm
  rw [mul_comm _ (↑_ : R), ← nsmul_eq_mul]
  apply nsmul_mem
  rcases Nat.eq_zero_or_pos m with rfl|hm'
  · rw [pow_zero, one_mul, Nat.sub_zero]
    exact D.mono (Nat.le_add_left ..) (hy n hn)
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rcases hle.eq_or_lt with rfl|hlt
  · rw [Nat.sub_self, pow_zero, mul_one]
    exact D.mono (Nat.le_add_right ..) (hx m hm')
  · have := D.mul (hx m hm') (hy _ (Nat.sub_pos_of_lt hlt))
    simpa only [Nat.add_sub_of_le hle] using this

variable (D)

/-- Saturated subgroup. -/
def lag : AddSubgroup R where
  carrier := {x | D.Bounded x}
  zero_mem' := ⟨0, fun _ hn => by rw [zero_pow hn.ne']; exact zero_mem _⟩
  neg_mem' := Bounded.neg
  add_mem' := Bounded.add

theorem mem_lag : x ∈ D.lag ↔ D.Bounded x := Iff.rfl

theorem pow_mem {i : ℕ} (hx : x ∈ D.entry 1 Nat.one_pos i) (n : ℕ) (hn : 0 < n) :
    x ^ n ∈ D.entry n hn (n*i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [Nat.one_mul, pow_one]
      exact hx
    · rw [pow_succ, Nat.succ_mul]
      exact D.mul (ih hn) hx

theorem bounded_of_pow {i k : ℕ} {hk : 0 < k} (hx : x ∈ D.entry 1 Nat.one_pos i)
    (hp : x ^ k ∈ D.entry k hk 0) : D.Bounded x := by
  refine ⟨k*i, fun n hn => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n k with h|h
    · exact D.mono (Nat.mul_le_mul_right i h) (D.pow_mem hx n hn)
    · have := D.mul hp (ih (n-k) (Nat.sub_lt hn hk) (Nat.sub_pos_of_lt h))
      simpa only [← pow_add, Nat.add_sub_of_le h.le, Nat.zero_add] using this

theorem le_lag : D.entry 1 Nat.one_pos 0 ≤ D.lag :=
  fun _ hx => ⟨0, fun n hn => by simpa only [Nat.mul_zero] using D.pow_mem hx n hn⟩

end Delay
end OAI.NumberTheory.Langlands.BlochKato.TP.RadAux

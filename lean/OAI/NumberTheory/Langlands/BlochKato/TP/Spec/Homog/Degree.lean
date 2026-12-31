module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Homogenizing exponents with a new variable
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog

variable {ι : Type} [Fintype ι]

abbrev Pos (ι : Type) := Option ι → ℕ
abbrev All (ι : Type) := Option ι → ℤ

def up : Pos ι →+ All ι where
  toFun x i := x i
  map_zero' := rfl
  map_add' _ _ := by ext; exact Nat.cast_add _ _

def down (x : All ι) : Pos ι := fun i => (x i).toNat

omit [Fintype ι] in
theorem up_inj : Function.Injective (up (ι := ι)) := fun _ _ h =>
  funext fun i => Int.ofNat_inj.mp (congrFun h i)

def ratio : (ι → ℤ) →+ All ι where
  toFun z i := Option.elim i (-(∑ i, z i)) z
  map_zero' := by ext (_|_) <;> simp
  map_add' x y := by ext (_|_) <;> simp [Finset.sum_add_distrib,add_comm]

theorem ratio_sum (z : ι → ℤ) : ∑ i, ratio z i = 0 := by
  simp [Fintype.sum_option, ratio]

/-- Positive exponent after clearing at level a and deducting already-paid m. -/
def exp (a m : ℕ) (z : ι → ℤ) : Pos ι :=
  down (fun i => a + ratio z i - m)

def Exact (a m : ℕ) (z : ι → ℤ) : Prop :=
  ∀ i, (exp a m z i : ℤ) = a + ratio z i - m

def d (ι : Type) [Fintype ι] := Fintype.card ι + 1

theorem exact_of {a m b : ℕ} {z : ι → ℤ}
    (hz : ∀ i, |z i| ≤ b) (h : m + d ι * b ≤ a) : Exact a m z := by
  rw [d, add_mul, one_mul] at h
  intro i
  apply Int.toNat_of_nonneg
  cases i with
  | some i =>
    change 0 ≤ a + z i - m
    have := (abs_le.mp (hz i)).1
    omega
  | none =>
    have r : ∑ i, z i ≤ (Fintype.card ι * b : ℕ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (abs_le.mp (hz i)).2)
    change 0 ≤ a + (-(∑ i, z i)) - m
    omega

theorem Exact.total {a m : ℕ} {z : ι → ℤ} (h : Exact a m z) :
    ∑ i, exp a m z i + d ι * m = d ι * a := by
  apply Int.ofNat_inj.mp
  unfold Exact at h
  simp [-Fintype.sum_option, Nat.cast_sum, h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ratio_sum, d]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Homog

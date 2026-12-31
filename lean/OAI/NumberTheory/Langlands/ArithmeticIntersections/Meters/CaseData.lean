module
import Mathlib.Analysis.Complex.ExponentialBounds

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Story
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Case

/-!
# Cube data for an ordinary shot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Story First Real

/-- The modulus condition only (without the strict margin in `Wide`). -/
def Boxable (E : Finset Nat.Primes) {o : OrdFrame} (c : Case o) : Prop :=
  ∀ p ∈ E, ∀ n, (p:ℕ) ^ c.b.q n ∣ (c.W.L n:ℕ)

lemma boxable {E o} {c : Case o} (h : c.Wide (E : Finset Nat.Primes)) :
    Boxable E c := fun p hp => (h p hp).2

namespace CaseData

variable {o : OrdFrame} (c : Case o)

@[instance_reducible] def cube (n : ℕ) : Cube where
  F := c.F
  color := c.b.g⁻¹
  N := c.W.L n
  q := c.b.q n
  a := exp (-c.b.y)
  b := exp (-c.b.x)

lemma width (n) : (cube c n).width = c.b.ℓ := by
  simp only [Cube.width,cube,← exp_sub,log_exp,Bin.ℓ]; ring

lemma nu (n) : (cube c n).nu = c.b.ν := by
  simp [Cube.nu,cube,exp_neg,Bin.ν]

lemma valid {E} (h : Boxable E c) (n) : (cube c n).Valid E where
  order := by
    change 0 < ⌈n.factorial * c.b.h⌉₊
    exact Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr n.factorial_pos) c.b.h_pos)
  a_pos := exp_pos _
  lt := exp_lt_exp.mpr (neg_lt_neg c.b.xy)
  width_lt := by
    rw [width]
    exact lt_of_le_of_lt c.b.narrow (by linarith [log_two_gt_d9])
  dvd p hp := h p hp n

end CaseData

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

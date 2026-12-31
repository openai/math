module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Cost.MCost
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Cost.Bound.Reflect
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Block jet factor estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MvPolynomial
open scoped Polynomial
open MPoly (slice)

variable {μ K : Type*} [Field K] (i : μ) {m : ℕ} {p q : MvPolynomial μ K}
variable {x y : K} {k l d : ℕ} {a b h : ℝ} {v : Cost K}

private theorem degree_base [DecidableEq μ] (j : μ) :
    degreeOf j (X i ^ m - C x) = if j = i then m else 0 := by
  have h (q : MvPolynomial μ K) : degreeOf j (q - C x) = degreeOf j q :=
    le_antisymm (by simpa using degreeOf_sub_le j q (C x))
      (by
        have h := degreeOf_add_le j (q - C x) (C x)
        rw [sub_add_cancel] at h
        simpa using h)
  rw [h, degreeOf_pow_eq _ _ _ (X_ne_zero _), degreeOf_X]
  split <;> simp

private theorem base_ne (hm : 0 < m) : X i ^ m - C x ≠ 0 := by
  classical
  intro h
  have := degree_base i (x := x) (m := m) i
  simp [h] at this
  omega

theorem factor_ne (hm : 0 < m) : factor i m x k ≠ 0 :=
  pow_ne_zero _ (base_ne i hm)

theorem degree_factor [DecidableEq μ] (hm : 0 < m) (j : μ) :
    degreeOf j (factor i m x k) = if j = i then k*m else 0 := by
  rw [factor, degreeOf_pow_eq _ _ _ (base_ne i hm), degree_base]
  split <;> simp

theorem Cost.MBound.factor (hp : v.MBound p a) (hm : 0 < m) (hx : v.allows x b) (hb : 0 ≤ b) :
    v.MBound (Ramp.factor i m x k * p) (a+k*(b+v.w)) := by
  refine Cost.mbound_of_block i hm (fun r e => ?_)
  rw [block_factor, mul_comm]
  exact (hp.block i _ _).mul_factor hx hb k

theorem Cost.MBound.unfactor (hp : v.MBound (Ramp.factor i m x k * p) a)
    (hm : 0 < m) (hs : degreeOf i (Ramp.factor i m x k * p) < m*d)
    (hx : v.allows x b) (hb : 0 ≤ b) :
    v.MBound p (a+d*(2*b+2*v.w)) := by
  have hs' : degreeOf i p < m*d := by
    by_cases h : p = 0
    · simpa [h] using hs
    rw [degreeOf_mul_eq (factor_ne i hm) h] at hs
    omega
  refine Cost.mbound_of_block i hm (fun r e => ?_)
  exact (hp.block i r e).div_factor (k := k) hx hb (block_short i d hs _ _) (block_short i d hs' _ _)
    (by rw [block_factor, mul_comm])

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

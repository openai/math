module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Basic
public import OAI.RingTheory.AbsoluteDerivation.Basic
import OAI.RingTheory.PowerSeries.Frobenius

/-!
# Taylor coefficients of formal motions

The linear coefficient of a formal motion is a derivation. In characteristic `p`
the coefficient of order `j` on a `p^n`-th power vanishes unless `p^n` divides `j`.
In that case it is the `p^n`-th power of the coefficient of order `j / p^n`.
-/

open OAI.RingTheory

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable (σ : FormalMotion A)

/-- Linear term of the letter. -/
noncomputable def deriv : AbsoluteDerivation (RingHom.id K) where
  toFun := σ.taylor 1
  map_add' := map_add _
  leibniz' x y := by
    rw [taylor_mul, Finset.Nat.sum_antidiagonal_succ (n := 0)]
    simp

lemma deriv_apply (x : K) : σ.deriv x = σ.taylor 1 x := rfl

lemma deriv_mem {x : K} (hx : x ∈ A) : σ.deriv x ∈ A := σ.taylor_mem 1 hx

@[simp] lemma deriv_algebraMap (a : k) : σ.deriv (algebraMap k K a) = 0 := by
  simp [deriv_apply, taylor_algebraMap]

variable {σ} {ι : Type*} {x : ι → K} {i : ι} {d : K}

lemma IsShift.deriv_move (h : σ.IsShift x i d) : σ.deriv (x i) = d := h.taylor_one_move

lemma IsShift.deriv_fix (h : σ.IsShift x i d) {j : ι} (hj : j ≠ i) : σ.deriv (x j) = 0 :=
  h.taylor_fix hj Nat.zero_lt_one

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {m : LogValuation K Γ} {c : Γ}

lemma Contracts.deriv_le (h : σ.Contracts m c) (y : K) :
    m (σ.deriv y) + ↑c ≤ m y := by
  simpa [deriv_apply] using h 1 y

lemma StrictlyContracts.deriv_lt (h : σ.StrictlyContracts m c) {y : K} (hy : y ≠ 0) :
    m (σ.deriv y) + ↑c < m y := by
  simpa [deriv_apply] using h 1 Nat.zero_lt_one y hy

end

/-!
## Taylor coefficients of Frobenius powers
-/

section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable (σ : FormalMotion A) (p : ℕ) [ExpChar K p]

lemma taylor_char_pow_iterate (n j : ℕ) (x : K) :
    σ.taylor j (x ^ p ^ n) = if p ^ n ∣ j then (σ.taylor (j / p ^ n) x) ^ p ^ n else 0 := by
  rw [taylor_apply, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow_iterate, taylor_apply]

lemma taylor_char_pow_iterate_mul (n j : ℕ) (x : K) :
    σ.taylor (p ^ n * j) (x ^ p ^ n) = (σ.taylor j x) ^ p ^ n := by
  rw [taylor_apply, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow_iterate_mul, taylor_apply]

lemma taylor_char_pow (j : ℕ) (x : K) :
    σ.taylor j (x ^ p) = if p ∣ j then (σ.taylor (j / p) x) ^ p else 0 := by
  rw [taylor_apply, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow, taylor_apply]

lemma taylor_char_pow_mul (j : ℕ) (x : K) :
    σ.taylor (p * j) (x ^ p) = (σ.taylor j x) ^ p := by
  rw [taylor_apply, map_pow, OAI.RingTheory.PowerSeries.coeff_char_pow_mul, taylor_apply]

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

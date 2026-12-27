module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compatible

/-!
# Rational local polynomial and values at integer shifts

We use the [local Euler factor conventions](../TateEulerDefs.lean).
`pFactor p n` is the **inverse** local factor (determinant, not its inverse)
for the Tate twist by `n`. Thus, for instance, for an elliptic E it is the
inverse local factor of L(E,n+1).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open Polynomial

variable (G : GS ℚ) (p : Nat.Primes)

open Classical in
/-- Rational characteristic polynomial of geometric Frobenius, covariant,
on inertia invariants. Needs rationality (e.g. `EulerCompatible`). -/
def eulerQ : Polynomial ℚ :=
  if h : ∃ P : Polynomial ℚ, G.euler (ratPlace p) = P.map (algebraMap ℚ ℂ)
  then h.choose else 0

/-- Rational value at integer shift of the inverse local factor. -/
def pFactor (n : ℤ) : ℚ :=
  (G.eulerQ p).reverse.eval ((p : ℚ) ^ (-n))

theorem map_pFactor (K : Type*) [Field K] [CharZero K] (n : ℤ) :
    (G.pFactor p n : K) =
    ((G.eulerQ p).map (algebraMap ℚ K)).reverse.eval ((p : K) ^ (-n)) := by
  let j := algebraMap ℚ K
  rw [show (p : K) ^ (-n) = j ((p : ℚ)^(-n)) by rw [map_zpow₀, map_natCast]]
  have hm (P : Polynomial ℚ) : (P.map j).reverse = P.reverse.map j := by
    ext
    rw [coeff_reverse, coeff_map, coeff_map, coeff_reverse,
      natDegree_map_eq_of_injective j.injective]
  rw [hm, eval_map_apply]
  rfl

namespace EulerCompatible

variable {G} {b : ℝ} (h : G.EulerCompatible b)

include h

theorem map_eulerQ :
    (G.eulerQ p).map (algebraMap ℚ ℂ) = G.euler (ratPlace p) := by
  rw [eulerQ, _root_.dite_eq_left (h.rational (ratPlace p))]
  exact (h.rational (ratPlace p)).choose_spec.symm

theorem map_eulerQ_padic (ℓ : Nat.Primes) (hℓ : ℓ ≠ p) :
    (G.eulerQ p).map (algebraMap ℚ ℚ_[ℓ]) =
    frobPoly true (G.ρV ℓ) (ratPlace p) := by
  let := padicComplex ℓ
  apply map_injective (algebraMap ℚ_[ℓ] ℂ) (algebraMap ℚ_[ℓ] ℂ).injective
  rw [Polynomial.map_map, ← h.eq_map_frobPoly (ratPlace p) ℓ hℓ, ← h.map_eulerQ]
  congr 1
  exact Subsingleton.elim _ _

theorem cast_pFactor (n : ℤ) :
    (G.pFactor p n : ℂ) = G.euler.D (ratPlace p) n := by
  rw [G.map_pFactor, h.map_eulerQ, Euler.D, ← Complex.cpow_intCast,
    Int.cast_neg]
  rfl

theorem eval_euler_ne_zero {n : ℤ} (hn : n ≠ -1) :
    (G.euler (ratPlace p)).eval ((p : ℂ) ^ n) ≠ 0 := by
  intro hc
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  rcases h.weight (ratPlace p)
    ((mem_roots (h.good.monic _).ne_zero).mpr hc) with he | he <;>
    rw [norm_zpow, Complex.norm_natCast] at he
  · change _ = (Real.sqrt p)⁻¹ at he
    have h2 : (p : ℝ) ^ (n+n) = (p : ℝ) ^ (-1 : ℤ) := by
      rw [zpow_neg, zpow_one, zpow_add₀ (by linarith : (p : ℝ) ≠ 0), he, ← sq, inv_pow,
        Real.sq_sqrt (by linarith)]
    have := (zpow_right_strictMono₀ hp).injective h2
    omega
  · exact hn ((zpow_right_strictMono₀ hp).injective (he.trans (zpow_neg_one _).symm))

theorem pFactor_ne_zero {n : ℤ} (hn : n ≠ -1) :
    G.pFactor p n ≠ 0 := by
  intro hc
  have hc' := G.map_pFactor p ℂ n
  rw [hc, Rat.cast_zero, h.map_eulerQ, zpow_neg] at hc'
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  let := invertibleOfNonzero (zpow_ne_zero n hp)
  have he := eval₂_reverse_eq_zero_iff (RingHom.id ℂ) ((p : ℂ)^n) (G.euler (ratPlace p))
  rw [eval₂_id, eval₂_id, invOf_eq_inv] at he
  exact h.eval_euler_ne_zero p hn (he.mp hc'.symm)

end EulerCompatible
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

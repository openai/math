module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Boundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Zeta.Real

/-!
# Signed orders and symmetries

The finite-level signed order agrees everywhere with the divisor of `xi`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common ArtinRep MFunc
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem signedOrder_eq (r : Irr Gal(K/ℚ)) (s : ℂ) :
    signedOrder r s = (xi r.artin).ord s := by
  classical
  unfold signedOrder
  split
  next hs =>
    have h1 : s ≠ 1 := by rintro rfl; simp [InStrip] at hs
    change (continuation r.artin.euler.L).ord s = _
    rw [finite_ord (xi_right _) hs.1]
    simp [h1]
  next hs => exact (xi_outside _ hs).symm

namespace Impl

theorem signedOrder_reflect (r : Irr Gal(K/ℚ)) (s : ℂ) :
    signedOrder r (1 - conj s) = signedOrder r s := by
  rw [signedOrder_eq, signedOrder_eq]
  exact (xi_fe _).ord_reflect s

theorem signedOrder_star (r : Irr Gal(K/ℚ)) (s : ℂ) :
    signedOrder (star r) s = signedOrder r (conj s) := by
  rw [signedOrder_eq, signedOrder_eq, xi_conj r.character_artin_star, ord_conjugate]

theorem signedOrder_summable (r : Irr Gal(K/ℚ)) :
    Summable fun s => |(signedOrder r s : ℝ)| / (1 + |s.im|)^2 := by
  simp_rw [signedOrder_eq]
  exact (xi_had _).summable_abs

private theorem trivial (s : ℂ) : signedOrder (K := K) 1 s = (xi (triv ℚ)).ord s := by
  rw [signedOrder_eq]
  congr 1
  exact xi_eq (by simp)

private theorem nonneg (s : ℂ) : 0 ≤ (xi (triv ℚ)).ord s := by
  rw [← xi_coind_self]
  exact xi_triv_nonneg ℚ s

theorem signedOrder_one_nonneg (s : ℂ) :
    0 ≤ signedOrder (K := K) 1 s := by
  rw [trivial]; exact nonneg s

theorem signedOrder_one_real (x : ℝ) :
    signedOrder (K := K) 1 x = 0 := by
  rw [trivial]
  by_cases hx : InStrip (x:ℂ)
  · rw [Zeta.xi_triv, ord_zero]
    exact Zeta.Z_ne hx.1 hx.2
  exact xi_outside _ hx

theorem signedOrder_character
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {r : Irr Gal(K/ℚ)} {r' : Irr Gal(L/ℚ)}
    (h : ∀ g, r.artin.character g = r'.artin.character g) :
    signedOrder r = signedOrder r' := by
  funext s; rw [signedOrder_eq, signedOrder_eq, xi_eq h]

end Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

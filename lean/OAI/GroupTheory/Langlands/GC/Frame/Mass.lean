module

public import OAI.GroupTheory.Langlands.GC.Range
public import OAI.GroupTheory.Langlands.GC.Frame
import OAI.NumberTheory.Langlands.Place.ProductFormula

/-!
# Local mass identity
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

namespace Frame

open NumberTheory.Langlands

variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [NontriviallyNormedField E] [LocalFld E]

private theorem m_one [IsUltrametricDist E] (ne : (resChar E).val ≠ p)
    (r : ℕ) : (modulus E ↑(p^r) : ℝ) = 1 := by
  have k := norm_natCast_one_of_coprime E
    ((norm_resChar E).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (resChar E).prop.one_lt)))
    ((Nat.coprime_primes (resChar E).prop hp.out).mpr ne)
  rw [coe_modulus,Nat.cast_pow,norm_pow,k,one_pow,one_pow]

private theorem local_mass (t : LocalTheory p E)
    {A B} (e : GMod.Pair A B (roots E p))
    (a : A.FiniteP p) (b : B.FiniteP p) (d : Nondegenerate e.mul) :
    (Nat.card (A.H 1) : ℝ) * modulus E (Nat.card A) =
      Nat.card (A.H 0) * (Nat.card (B.H 0) : ℝ) := by
  rcases LocalFld.dichotomy E with h|h
  · rw [coe_modulus,IsArch.norm_nat]
    exact_mod_cast t.euler_arch e a b d
  · have := a.finite
    rw [t.euler e a b d, card_eq_len p a.killed]
    split
    · next h =>
      rw [coe_modulus,Nat.cast_pow,norm_pow, (show ‖(p : E)‖ = (p : ℝ)⁻¹ by
        rw [← h,norm_resChar]),inv_pow,inv_pow]
      push_cast
      rw [mul_assoc (_ * _),mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p)))),mul_one]
    · next h =>
      rw [m_one h,pow_zero,mul_one,mul_one,Nat.cast_mul]

variable {K : Type} [Field K] [NumberField K] {S : Finset (Place K)}

private theorem product (h : Ample p S) (r : ℕ) :
    ∏ v : S, (modulus v.val.Comp ↑(p^r) : ℝ) = 1 := by
  have k := Place.product_formula_real (K := K) (Nat.cast_ne_zero.mpr (NeZero.ne (p^r)))
  simp only [map_natCast] at k
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)] at k
  · exact (Finset.prod_attach S _).trans k
  · intro v hv
    cases v with
    | infinite v => exact h.arch v
    | finite v =>
      apply h.fin v
      exact by_contra fun e ↦ hv (m_one (v.resChar_comp.symm ▸ e) r)

theorem mass (F : Frame S p) (h : Ample p S) (X : DM p F.D) :
    Nat.card ((GS.locs S).P X.A 1) =
      Nat.card ((GS.locs S).P X.A 0) * Nat.card ((GS.locs S).P X.B 0) := by
  have k : ∏ v : S, (modulus v.val.Comp (Nat.card X.A) : ℝ) = 1 := by
    rw [card_eq_len p X.hA.killed,product h]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, ← mul_one (Nat.card _ : ℝ),← k,Nat.card_pi,Nat.card_pi,Nat.card_pi]
  simp only [Nat.cast_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ ↦ local_mass (F.t v)
    (pairLoc _ X.e _) (X.hA.res _) (X.hB.res _) (nondegenerate_pairLoc _ _ _ X.dual)

end Frame
end OAI.GroupTheory.Langlands.GC

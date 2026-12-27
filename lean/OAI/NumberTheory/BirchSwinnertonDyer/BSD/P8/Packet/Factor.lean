module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet.Rates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Induced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Local

/-!
# Cyclic conductor factorization
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet

open Common BSDSpec.Conductor BSDSpec.Abelian
open Rational _root_.Representation Representation

section

variable {M N : Type} [Field M] [NumberField M] [Places M]
    [Field N] [NumberField N] [Places N] [Algebra M N] [IsGalois M N]
    (A : AV M) (i : N →ₐ[M] AlgebraicClosure M)

/-- Regular representation version of `Rational.perm_L`; same proof. -/
private theorem regular_L {s : ℂ} (hs : 1/2 < s.re) :
    (T A i (.of (leftRegular ℂ _))).L s = (A.bc (algebraMap M N)).euler.L s := by
  have he : T A i (.of (leftRegular ℂ _)) =
      ((A.bc (algebraMap M N)).res M).euler := by
    funext v
    let := padicComplex (auxPrime v)
    obtain ⟨e⟩ := equiv_regular A i (auxPrime v)
    rw [factor]
    exact frobPoly_equiv true e v
  rw [he]
  have hs' : 3/2 < (s+1).re := by simp; linarith
  simpa only [AV.L, add_sub_cancel_right] using (A.bc (algebraMap M N)).res_L M hs'

private theorem regular_prod {ι : Type} [Fintype ι]
    (W : ι → FiniteRep ℂ Gal(N/M))
    (h : ∀ g, (leftRegular ℂ _).character g = ∑ d, (W d).character g)
    {s : ℂ} (hs : 1/2 < s.re) :
    (A.bc (algebraMap M N)).euler.L s = ∏ d, (T A i (W d)).L s := by
  let U : FiniteRep ℂ Gal(N/M) := .of (leftRegular ℂ _)
  have e := logL_linear A i (U.prod U) U W (fun _ => 1) (fun g => by
    change (U.ρ.prod U.ρ).character g - U.ρ.character g = _
    simp only [character_prod, Pi.add_apply, add_sub_cancel_right,
      Rat.cast_one, one_mul]
    exact h _) hs
  rw [Rational.prod, logL_mul (good ..) (good ..) (by linarith),
    add_sub_cancel_right] at e
  rw [← regular_L A i hs, ← Rational.exp_logL A i U hs, e, Complex.exp_sum]
  simp only [Rat.cast_one, one_mul, Rational.exp_logL _ _ _ hs]

end

variable {q : Nat.Primes} {n : ℕ} (χ : Character q n)

private theorem orthogonal {j : ℕ} (hj : j ≠ 0) (hj' : j < n) :
    ∑ z ∈ wheel n, z^j = 0 := by
  have hn : 0 < n := by omega
  obtain ⟨ζ,hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n :=
    ⟨_,Complex.isPrimitiveRoot_exp _ hn.ne'⟩
  apply (mul_eq_zero_iff_left (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hj hj'))).mp
  rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
  exact Finset.sum_bijective (ζ * ·)
    (Equiv.mulLeft₀ ζ (hζ.ne_zero hn.ne')).bijective
    (by simp [wheel_mem hn, mul_pow, hζ.pow_eq_one])
    (fun _ _ => (mul_pow ..).symm)

private def ψ (z : ℂ) : Gal(K q n/ℚ) →* ℂ :=
  invMonoidHom.comp ((Character.phase n z).comp χ.κ.toMonoidHom)

private theorem orbit_char (g) :
    (leftRegular ℂ _).character g =
      ∑ z : wheel n, (line (ψ χ z)).character g := by
  classical
  simp_rw [character_line]
  rw [character_leftRegular, Finset.univ_eq_attach,
    Finset.sum_attach (f := fun z => ψ χ z g)]
  split_ifs with hg
  · subst g
    rw [IsGalois.card_aut_eq_finrank, χ.K_finrank]
    simp [wheel_card χ.pos]
  · have := χ.neZero
    have hj : ((χ.κ g)⁻¹).toAdd.val ≠ 0 := by
      rw [Ne, ZMod.val_eq_zero]
      change (χ.κ g)⁻¹ ≠ 1
      simpa using hg
    symm
    refine (Finset.sum_congr rfl ?_).trans (orthogonal hj (ZMod.val_lt _))
    intro z hz
    change (Character.phase n z (χ.κ g))⁻¹ = _
    rw [← map_inv, Character.phase_apply χ.pos.ne' ((wheel_mem χ.pos).mp hz)]

private theorem inflate_line (i : K q n →ₐ[ℚ] AlgebraicClosure ℚ) (z : ℂ) :
    inflate i (.of (line (ψ χ z))) = twistLine (χ.geo z) := by
  ext1 g
  apply LinearMap.ext
  intro x
  change (Character.phase n z (χ.κ (GalAbs.quotient i g)))⁻¹ * x = χ.geo z g * x
  rw [χ.κ_quotient]
  rfl

theorem factorization (A : AV ℚ) [Places (K q n)] (s : ℂ) (hs : 1/2 < s.re) :
    (A.bc (algebraMap ℚ (K q n))).euler.L s = ∏ z ∈ wheel n, spiral A χ z s := by
  let i : K q n →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  rw [regular_prod A i (fun z : wheel n => .of (line (ψ χ z))) (orbit_char χ) hs,
    ← Finset.prod_attach (wheel n)]
  refine Finset.prod_congr (Finset.univ_eq_attach _) (fun z _ => ?_)
  rw [spiral, ← inflate_line χ i]

theorem prices_of_leading (A : AV ℚ)
    (h : ∀ (M : Type) [Field M] [NumberField M] [Places M],
      let X := A.bc (algebraMap ℚ M)
      HasLead X.euler.L X.rank X.B)
    (sound : ∀ {q : Nat.Primes} {n : ℕ} (χ : Character q n),
      A.GoodAt (ratPlace q) → χ.Sound A.spec) :
    A.Prices :=
  Data.prices {
    bottom := h ℚ
    layer := fun χ => (h _).congr (factorization χ A)
    sound := sound
  }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet

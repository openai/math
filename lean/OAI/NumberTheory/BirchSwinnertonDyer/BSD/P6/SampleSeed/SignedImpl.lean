module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Signed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Cris

/-!
# Euler data for the Gaussian seed, via local characters
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open Common P4 Module

variable (p : Nat.Primes)

private def sign : GalAbs ℚ_[p] →ₜ* ℤ :=
  ⟨Rose.ε p, (Rose.ε_locallyConstant p).continuous⟩

private lemma mk_signed (Y : SampleSeed) (χ : GalAbs ℚ_[p] →ₜ* ℤ)
    (h : Fintype.card Y.coeff.ι = 1)
    (hs : ∀ (ℓ : Nat.Primes) (g : GalAbs ℚ_[p]),
      (Y.coeff.atPrime p ℓ).act g = ((χ g : ℤ_[ℓ]) * (cyc ℚ_[p] ℓ g).val) • 1) :
    Y.Signed p χ where
  dim ℓ := by
    change finrank ℚ_[ℓ] (Y.coeff.ι → ℚ_[ℓ]) = 1
    rwa [finrank_fintype_fun_eq_card]
  act ℓ g x := by
    change Matrix.mulVec (((Y.coeff.atPrime p ℓ).act g).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) x = _
    rw [hs, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
      map_mul, map_intCast, Matrix.smul_mulVec, Matrix.one_mulVec, tateChar_one, mul_comm]

private lemma signed : rose.Signed p (sign p) :=
  mk_signed p rose _ Fintype.card_unit fun ℓ g => Rose.Y_atPrime_act ℓ p g

lemma signed_or_ell_impl (Y : SampleSeed) :
    (∃ χ, Y.Signed p χ) ∨ ∃ E, Y = ell E := by
  cases Y with
  | tate =>
    refine Or.inl ⟨1, mk_signed p tate _ Fintype.card_unit fun ℓ g => ?_⟩
    change Coeff.tate.act ℓ ((ratPlace p).loc g) = (((1 : ℤ) : ℤ_[ℓ]) * _) • 1
    rw [Coeff.tate_act, cyc_loc, Int.cast_one, one_mul]
    rfl
  | ell E => exact Or.inr ⟨E, rfl⟩
  | rose => exact Or.inl ⟨_, signed p⟩

variable {ℓ : Nat.Primes}

open Polynomial in
lemma rose_map_eulerQ_impl (hne : ℓ ≠ p) :
    (rose.eulerQ p).map (algebraMap ℚ ℚ_[ℓ]) =
      frobPoly true (rose.coeff.matRep ℓ).V.ρ (ratPlace p) := by
  let V := (rose.coeff.matRep ℓ).V
  let v := ratPlace p
  let : Module.Finite ℚ_[ℓ] V := inferInstanceAs (Module.Finite ℚ_[ℓ] (rose.coeff.ι → ℚ_[ℓ]))
  have h (g : GalAbs ℚ_[p]) (x) :
      V.ρ (v.loc g) x =
        (tateChar ℚ_[p] ℓ ℚ_[ℓ] 1 g * (Rose.ε p g : ℚ_[ℓ])) • x :=
    (signed p).act ℓ g x
  change _ = frobPoly true V.ρ v
  simp only [eulerQ]
  split
  · next hp =>
      rw [Polynomial.map_one]
      symm
      apply (frobPoly_monic ..).natDegree_eq_zero.mp
      have he : inertiaSpace V.ρ v.inertia = ⊥ := by
        obtain ⟨g, hg, hn⟩ : ∃ g ∈ localInertia ℚ_[p], Rose.ε p g = -1 := by
          rw [show p = Rose.two from Subtype.ext hp]
          exact Rose.ε_ramified
        refine eq_bot_iff.mpr fun x hx => ?_
        have he := ((mem_inertiaSpace ..).mp hx) (v.loc g) ⟨g, hg, rfl⟩
        rw [h, tateChar_inertia hne hg, hn, Int.cast_neg, Int.cast_one, one_mul, neg_one_smul] at he
        exact neg_eq_self.mp he
      rw [frobPoly_eq, LinearMap.charpoly_natDegree, he, finrank_bot]
  · next hp =>
      have hu : v.inertia ≤ V.ρ.ker := by
        rintro _ ⟨g, hg, rfl⟩
        rw [MonoidHom.mem_ker]
        refine LinearMap.ext fun x => ?_
        change GalAbs ℚ_[p] at g
        change V.ρ (v.loc g) x = _
        rw [h, tateChar_inertia hne hg, Rose.ε_inertia p hp hg, Int.cast_one, mul_one, one_smul]
        rfl
      have hf : V.ρ (v.frob true) = ((ZMod.χ₄ p.val : ℚ_[ℓ]) / p.val) • 1 := by
        rw [FPlace.frob_true, FPlace.arithFrob, ← map_inv]
        have hF : tateChar ℚ_[p] ℓ ℚ_[ℓ] 1 (localFrob ℚ_[p])⁻¹ = (p : ℚ_[ℓ])⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          have hh := tateChar_frob hne 1
          rw [zpow_one] at hh
          rw [← hh, ← map_mul, inv_mul_cancel, map_one]
        refine LinearMap.ext fun x => ?_
        change V.ρ (v.loc (localFrob ℚ_[p])⁻¹) x = _
        rw [h, hF, Rose.ε_inv, Rose.ε_localFrob p hp, div_eq_mul_inv, mul_comm]
        rfl
      have hd : finrank ℚ_[ℓ] V = 1 := (signed p).dim ℓ
      rw [frobPoly_unramified _ _ _ hu, hf, charpoly_scalar hd]
      simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

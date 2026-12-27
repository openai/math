module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SeedAPI
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Off-diagonal factors

Identify the shifts used in samples with local Tate twists. With disparate
primes, express their inertia-invariant factors at 0 by the shifted factor
of the seed.
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common

namespace P4.Coeff

variable (V : Coeff) (n : ℕ) (p ℓ : Nat.Primes)

lemma shift_tate (g : GalAbs ℚ_[p]) (x) :
    ((V.shift n).atPrime p ℓ).V.ρ g x =
    ((V.atPrime p ℓ).V.tateTwist ℓ n).ρ g x := by
  rw [CRep.tateTwist_ρ, tateChar_apply]
  change ((V.shift n).matRep ℓ).V.ρ ((ratPlace p).loc g) x = _
  rw [V.shift_V, cyc_loc, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  rfl

/-- Local Tate shift on rational realizations (identity on vectors). -/
@[expose] def shiftIso : ((V.shift n).atPrime p ℓ).V ≅ (V.atPrime p ℓ).V.tateTwist ℓ n where
  hom := ⟨.id, V.shift_tate n p ℓ, continuous_id⟩
  inv := ⟨.id, fun _ _ => (V.shift_tate n p ℓ _ _).symm, continuous_id⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma shift_tateInt (g : GalAbs ℚ_[p]) (x) :
    ((V.shift n).atPrime p ℓ).toCRep.ρ g x =
    ((V.atPrime p ℓ).toCRep.tateTwist ℓ n).ρ g x := by
  rw [CRep.tateTwist_ρ, tateChar_apply]
  change Matrix.mulVec ((V.shift n).act ℓ ((ratPlace p).loc g)) x = _
  rw [V.shift_act, cyc_loc, zpow_natCast, Units.val_pow_eq_pow_val,
    Matrix.smul_mulVec]
  rfl

/-- Integral counterpart. -/
@[expose] def shiftIntIso :
    ((V.shift n).atPrime p ℓ).toCRep ≅ (V.atPrime p ℓ).toCRep.tateTwist ℓ n where
  hom := ⟨.id, V.shift_tateInt n p ℓ, continuous_id⟩
  inv := ⟨.id, fun _ _ => (V.shift_tateInt n p ℓ _ _).symm, continuous_id⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

end P4.Coeff

namespace Common

variable {p ℓ : Nat.Primes} (hne : ℓ ≠ p)
include hne

omit hne in
private lemma det_aux {k G X Y : Type} [Field k] [Group G]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (W : Representation k G X) (V : Representation k G Y)
    (I : Subgroup G) [I.Normal] (j : X ≃ₗ[k] Y) (c : G → k)
    (hj : ∀ g x, j (W g x) = c g • V g (j x))
    (hc : ∀ g ∈ I, c g = 1) (g : G) :
    LinearMap.det (1 - W.toInvariants I g) =
    LinearMap.det (1 - c g • V.toInvariants I g) := by
  have hI : (inertiaSpace W I).map j.toLinearMap = inertiaSpace V I := by
    ext x
    obtain ⟨y,rfl⟩ := j.surjective x
    have hx : j y ∈ (inertiaSpace W I).map j.toLinearMap ↔ y ∈ inertiaSpace W I := by
      refine ⟨?_, fun hy => ⟨y,hy,rfl⟩⟩
      rintro ⟨z,hz,h⟩; exact j.injective h ▸ hz
    rw [hx, mem_inertiaSpace, mem_inertiaSpace]
    refine forall_congr' fun g => forall_congr' fun hg => ?_
    rw [← j.injective.eq_iff, hj, hc g hg, one_smul]
  let i := j.ofSubmodules _ _ hI
  rw [← LinearMap.det_conj _ i]
  congr 1
  ext x : 1
  obtain ⟨x,rfl⟩ := i.surjective x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    i.symm_apply_apply]
  apply Subtype.ext
  change j (x.val - W g x.val) = j x.val - c g • V g (j x.val)
  rw [map_sub, hj]

lemma CRep.det_factor_twist (V W : CRep ℚ_[ℓ] (GalAbs ℚ_[p])) [ContinuousSMul ℚ_[ℓ] V]
    (n : ℤ) (e : W ≅ V.tateTwist ℓ n) :
    LinearMap.det (1 - W.ρ.toInvariants (localInertia ℚ_[p]) (localFrob ℚ_[p])⁻¹) =
    LinearMap.det (1 - (p : ℚ_[ℓ])^(-n) •
      V.ρ.toInvariants (localInertia ℚ_[p]) (localFrob ℚ_[p])⁻¹) := by
  let j : W ≃ₗ[ℚ_[ℓ]] V := (repEquivOfIso e).toLinearEquiv
  have hj (g) (x) :
      j (W.ρ g x) = tateChar ℚ_[p] ℓ ℚ_[ℓ] n g • V.ρ g (j x) := e.hom.comm g x
  have hc : tateChar ℚ_[p] ℓ ℚ_[ℓ] n (localFrob ℚ_[p])⁻¹ = (p : ℚ_[ℓ]) ^ (-n) := by
    rw [zpow_neg, ← tateChar_frob hne n]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
  rw [← hc]
  exact det_aux _ _ _ j _ hj (fun _ h => tateChar_inertia hne h n) _

end Common

namespace P6.SampleSeed

variable (Y : SampleSeed) {p ℓ : Nat.Primes} (hne : ℓ ≠ p)
include hne

lemma offdiag :
    ((Y.coeff.atPrime p ℓ).V.ρ.toInvariants (localInertia ℚ_[p])
      (localFrob ℚ_[p])⁻¹).charpoly =
    (Y.eulerQ p).map (algebraMap ℚ ℚ_[ℓ]) := by
  rw [Y.map_eulerQ_away hne, frobPoly_local]
  rfl

lemma det_twist (W : CRep ℚ_[ℓ] (GalAbs ℚ_[p])) (n : ℤ)
    (e : W ≅ (Y.coeff.atPrime p ℓ).V.tateTwist ℓ n) :
    LinearMap.det (1 - W.ρ.toInvariants (localInertia ℚ_[p]) (localFrob ℚ_[p])⁻¹) =
    (Y.pFactor p n : ℚ_[ℓ]) := by
  have hp : (p : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [map_pFactor, ← Y.offdiag hne, eval_charpoly_reverse _ (zpow_ne_zero _ hp)]
  exact CRep.det_factor_twist hne _ _ _ e

lemma det_obj (n : ℕ) :
    LinearMap.det (1 - ((Y.obj n).atPrime p ℓ).V.ρ.toInvariants
      (localInertia ℚ_[p]) (localFrob ℚ_[p])⁻¹) =
    (Y.δ n p : ℚ_[ℓ]) :=
  Y.det_twist hne _ n (Y.coeff.shiftIso n p ℓ)

end P6.SampleSeed
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer

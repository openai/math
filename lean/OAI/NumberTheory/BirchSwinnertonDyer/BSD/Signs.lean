module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Offdiag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GaleTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Artin

/-!
# Sign and Tate representations

A common special case on and off the diagonal.
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory Function Module Filter Topology

namespace Common.Hodge

variable (p : Nat.Primes) (χ : Gp p →ₜ* ℤ) (ℓ : Nat.Primes)

lemma signLine_finite :
    ∀ᶠ g in 𝓝 1, (signLine p χ ℓ).ρ g = 1 := by
  have h : ∀ᶠ g in 𝓝 1, χ g = 1 := by
    have h : Tendsto χ (𝓝 1) (𝓝 (χ 1)) := χ.continuous.tendsto 1
    rw [map_one, nhds_discrete ℤ, tendsto_pure] at h
    exact h
  refine h.mono fun g hg => LinearMap.ext fun x => ?_
  rw [signLine_ρ, hg, Int.cast_one, one_mul, End.one_apply]

lemma signLine_pcris : IsPCris p (signLine p χ p) :=
  IsPCris.artin (signLine_finite p χ p)

lemma signLine_twist_dim (n : ℤ) :
    finrank (Snow p) (Air p ((signLine p χ p).tateTwist p n)) = 1 := by
  rw [((signLine_pcris p χ).twist n).finrank_eq]
  exact finrank_self _

open TensorProduct

lemma Air.weil_sign (w : WeilP p) (x : Air p (signLine p χ p)) :
    weil p _ w x = (χ w.gal : Snow p) • x := by
  obtain ⟨x,rfl⟩ := (artinEquiv p _ (signLine_finite p χ p)).surjective x
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | tmul a x =>
    rw [artinEquiv_tmul, map_smul, weil_artin]
    have h : (signLine p χ p).ρ w.gal x = (χ w.gal : ℚ_[p]) • x := rfl
    rw [h, map_smul, smul_comm, ← IsScalarTower.algebraMap_smul (Snow p), map_intCast]

lemma Air.weil_signTwist (w : WeilP p) (n : ℤ)
    (x : Air p ((signLine p χ p).tateTwist p n)) :
    weil p _ w x = ((p : Snow p) ^ (n*w.deg) * (χ w.gal : Snow p)) • x := by
  obtain ⟨x,rfl⟩ := (twist p _ n).surjective x
  rw [weil_twist, weil_sign, map_smul, smul_smul]

variable {p ℓ}

lemma signLine_twist_smooth (hne : ℓ ≠ p) (n : ℤ) :
    ∀ᶠ g : localInertia ℚ_[p] in 𝓝 1,
      ((signLine p χ ℓ).tateTwist ℓ n).ρ g = 1 := by
  refine ((continuous_subtype_val.tendsto (1 : localInertia ℚ_[p])).eventually
    (signLine_finite p χ ℓ)).mono fun g hg => LinearMap.ext fun x => ?_
  rw [CRep.tateTwist_ρ, tateChar_inertia hne g.property, one_smul, hg]

lemma tateChar_weil (hne : ℓ ≠ p) (n : ℤ) (w : WeilP p) :
    tateChar ℚ_[p] ℓ ℚ_[ℓ] n w.gal = (p : ℚ_[ℓ]) ^ (n*w.deg) := by
  let F := localFrob ℚ_[p]
  have hi : w.gal / F ^ w.deg ∈ localInertia ℚ_[p] := by
    rw [← localDegreeMap_eq_one_iff, map_div, map_zpow, localDegreeMap_frob, w.degree,
      div_self']
  rw [← div_mul_cancel w.gal (F ^ w.deg), map_mul, tateChar_inertia hne hi,
      one_mul, zpow_mul, ← tateChar_frob hne]
  exact map_zpow _ _ _

lemma signLine_twist_ρ (hne : ℓ ≠ p) (n : ℤ) (w : WeilP p) (x) :
    ((signLine p χ ℓ).tateTwist ℓ n).ρ w.gal x =
    ((p : ℚ_[ℓ]) ^ (n*w.deg) * (χ w.gal : ℚ_[ℓ])) • x := by
  rw [CRep.tateTwist_ρ, tateChar_weil hne, mul_smul]
  rfl

end Common.Hodge

namespace P6.SampleSeed

open Common Common.Hodge

def Signed.iso {Y : SampleSeed} {p : Nat.Primes} {χ : Gp p →ₜ* ℤ}
    (h : Y.Signed p χ) (ℓ : Nat.Primes) :
    (Y.coeff.atPrime p ℓ).V ≅ (signLine p χ ℓ).tateTwist ℓ 1 := by
  let e : (Y.coeff.atPrime p ℓ).V ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
    LinearEquiv.ofFinrankEq _ _ ((h.dim ℓ).trans (finrank_self _).symm)
  refine CRep.isoOfRepEquiv { e with isIntertwining' := fun g => LinearMap.ext fun x => ?_ }
  change e ((Y.coeff.atPrime p ℓ).V.ρ g x) = ((signLine p χ ℓ).tateTwist ℓ 1).ρ g (e x)
  rw [h.act, map_smul, CRep.tateTwist_ρ, mul_smul]
  rfl

end P6.SampleSeed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD

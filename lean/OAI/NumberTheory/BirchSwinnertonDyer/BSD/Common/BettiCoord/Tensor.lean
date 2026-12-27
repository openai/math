module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LatticeWeil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny

/-!
# The Poincaré matrix in Betti bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Module _root_.Matrix Matrix GS

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
variable (A B : AV K) (u : B.Hom A.dual)
variable {ι κ : Type} (b : Basis ι ℤ A.betti) (c : Basis κ ℤ B.betti)
variable (η : AlgebraicClosure K →ₐ[K] ℂ) (ℓ : Nat.Primes)
variable (i : AlgebraicClosure ℚ →+* AlgebraicClosure K)

def tensor : Matrix ι κ ℤ :=
  .of fun j k => A.poincare.betti (b j) (u.onBetti (c k))

def weil : A.Tp ℓ →ₗ[ℤ_[ℓ]] B.Tp ℓ →ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
  ((A.weilT ℓ).comp (u.onTp ℓ)).flip.compr₂ (Gm.bettiGenOverT ℓ i).symm.toLinearMap

omit [CharZero K] [Algebra K ℂ] in
lemma weil_apply (x y) :
    weil A B u ℓ i x y = (Gm.bettiGenOverT ℓ i).symm (A.weilT ℓ (u.onTp ℓ y) x) := rfl

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma tensor_cast (hi : ∀ x, η (i x) = qbarComplex x) :
    (tensor A B u b c).castInt ℤ_[ℓ] =
      LinearMap.toMatrix₂ (T _ b η ℓ) (T _ c η ℓ) (weil A B u ℓ i) := by
  ext j k
  rw [LinearMap.toMatrix₂_apply, T_apply, T_apply, weil_apply,
    u.onTp_bettiT, A.weilT_betti η ℓ i hi, LinearEquiv.symm_apply_apply]
  rfl

lemma tensor_simil (g) :
    (rhoZ _ b η ℓ g).valᵀ * (tensor A B u b c).castInt ℤ_[ℓ] * (rhoZ _ c η ℓ g).val =
      (cyc K ℓ g).val • (tensor A B u b c).castInt ℤ_[ℓ] := by
  obtain ⟨i,h⟩ := qbar_link η
  rw [tensor_cast _ _ _ _ _ η _ i.toRingHom h, rhoZ_val, rhoZ_val,
    ← LinearMap.toMatrix₂_compl₁₂, ← map_smul]
  congr 1
  ext x y
  have ht : u.onTp ℓ (B.ρT ℓ g y) = _ :=
    LinearMap.congr_fun (onTp_comm ℓ u g) y
  rw [LinearMap.compl₁₂_apply, weil_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    weil_apply, ht, LinearMap.comp_apply, A.weilT_gal, Gm.bettiGenOverT_symm_act, smul_eq_mul]

lemma tensor_mulVec {y} (hy : (tensor A B u b c).castInt ℤ_[ℓ] *ᵥ y = 0) :
    u.onTp ℓ (t _ c η ℓ y) = 0 := by
  obtain ⟨i,h⟩ := qbar_link η
  rw [tensor_cast _ _ _ _ _ η _ i.toRingHom h] at hy
  apply (A.bijective_weilT ℓ).1
  rw [map_zero]; apply LinearMap.ext; intro x
  obtain ⟨x,rfl⟩ := (t _ b η ℓ).surjective x
  apply (Gm.bettiGenOverT ℓ i.toRingHom).symm.injective
  rw [← weil_apply, t, t, ← dotProduct_toMatrix₂_mulVec]
  simpa using congrArg (dotProduct x) hy

include η ℓ

lemma tensor_skew (f : A.Hom A.dual) (hf : AV.IsPolarization f) :
    (tensor A A f b b)ᵀ = -tensor A A f b b := by
  obtain ⟨i,h⟩ := qbar_link η
  apply Matrix.castInt_injective ℤ_[ℓ]
  rw [castInt_neg, castInt_transpose, tensor_cast _ _ _ _ _ η _ i.toRingHom h]
  ext j k
  rw [transpose_apply, LinearMap.toMatrix₂_apply, neg_apply, LinearMap.toMatrix₂_apply,
    weil_apply, weil_apply, hf.weilT_skew, map_neg]

lemma tensor_det (c' : Basis ι ℤ B.betti) (h : u.IsIsogeny) :
    (tensor A B u b c').det ≠ 0 := by
  intro eq
  have hdet : ((tensor A B u b c').castInt ℤ_[ℓ]).det = 0 :=
    ((Int.castRingHom ℤ_[ℓ]).map_det _).symm.trans (by rw [eq,map_zero])
  obtain ⟨y,hne,hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hne
  apply (t _ c' η ℓ).injective
  apply h.injective_onTp ℓ
  rw [tensor_mulVec _ _ _ _ _ _ _ hy, map_zero, map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord

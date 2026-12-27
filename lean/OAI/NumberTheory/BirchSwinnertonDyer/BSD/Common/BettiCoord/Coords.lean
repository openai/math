module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeTate
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops

/-!
# Coordinates in Betti bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Module _root_.Matrix Matrix GS

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
variable (G H : GS K) [G.IsSmooth] [G.GeomConnected] [G.FiniteType]
  [H.IsSmooth] [H.GeomConnected] [H.FiniteType]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (b : Basis ι ℤ G.betti) (c : Basis κ ℤ H.betti)
variable (η : AlgebraicClosure K →ₐ[K] ℂ) (ℓ : Nat.Primes)

def T : Basis ι ℤ_[ℓ] (G.Tp ℓ) :=
  (b.baseChange ℤ_[ℓ]).map (G.bettiT_baseChange η ℓ).equiv

omit [Fintype ι] [DecidableEq ι] in
lemma T_apply (i) : T G b η ℓ i = G.bettiT η ℓ (b i) := by
  rw [T, Basis.map_apply, Basis.baseChange_apply, IsBaseChange.equiv_tmul, one_smul]

lemma T_repr (x : G.betti) (i) :
    (T G b η ℓ).repr (G.bettiT η ℓ x) i = b.repr x i := by
  conv_lhs => rw [← b.sum_repr x]
  simp [-Basis.sum_repr, ← T_apply G b, map_zsmul, Finsupp.single_apply]

def t : (ι → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] G.Tp ℓ := (T G b η ℓ).equivFun.symm

lemma t_single (i) :
    t G b η ℓ (Pi.single i 1) = G.bettiT η ℓ (b i) := by
  rw [t, Basis.equivFun_symm_single, T_apply]

def rhoZ : GalAbs K →* GL ι ℤ_[ℓ] :=
  ((LinearMap.toMatrixAlgEquiv (T G b η ℓ)).toAlgHom.toMonoidHom.comp (G.ρT ℓ)).toHomUnits

lemma rhoZ_val (g) :
    (rhoZ G b η ℓ g).val = LinearMap.toMatrix (T G b η ℓ) (T G b η ℓ) (G.ρT ℓ g) := rfl

lemma t_action (g x) :
    t G b η ℓ ((rhoZ G b η ℓ g).val *ᵥ x) = G.ρT ℓ g (t G b η ℓ x) := by
  obtain ⟨z,rfl⟩ := (t G b η ℓ).symm.surjective x
  apply (t G b η ℓ).symm.injective
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  exact LinearMap.toMatrix_mulVec_repr (T G b η ℓ) (T G b η ℓ) (G.ρT ℓ g) z

lemma rhoZ_val_eq (g) (m : Matrix ι ι ℤ_[ℓ])
    (t' : (ι → ℤ_[ℓ]) ≃ₗ[ℤ_[ℓ]] G.Tp ℓ)
    (ht : ∀ i, t' (Pi.single i 1) = G.bettiT η ℓ (b i))
    (ha : ∀ x, t' (m *ᵥ x) = G.ρT ℓ g (t' x)) :
    (rhoZ G b η ℓ g).val = m := by
  have h : t' = t G b η ℓ := by
    refine LinearEquiv.toLinearMap_injective ((Pi.basisFun _ _).ext fun i => ?_)
    rw [Pi.basisFun_apply]; exact (ht i).trans (t_single ..).symm
  subst t'
  exact ext_of_mulVec_single fun x => (t G b η ℓ).injective (by rw [ha, t_action])

def mat (f : G ⟶ H) := LinearMap.toMatrix b c f.onBetti

lemma move (f : G ⟶ H) (g) :
    (rhoZ H c η ℓ g).val * (mat G H b c f).castInt ℤ_[ℓ] =
      (mat G H b c f).castInt ℤ_[ℓ] * (rhoZ G b η ℓ g).val := by
  have h : (mat G H b c f).castInt ℤ_[ℓ] =
      LinearMap.toMatrix (T G b η ℓ) (T H c η ℓ) (f.onTp ℓ) := by
    ext j i
    rw [castInt_apply, mat, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      T_apply, f.onTp_bettiT, T_repr]
  rw [h, rhoZ_val, rhoZ_val, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp,
    onTp_comm]

omit [G.FiniteType] [G.GeomConnected] [H.FiniteType] [H.GeomConnected] [CharZero K]

lemma mat_retract (i : G ⟶ H) (r : H ⟶ G) (h : i ≫ r = 𝟙 _) :
    mat H G c b r * mat G H b c i = 1 := by
  rw [mat, mat, ← LinearMap.toMatrix_comp, ← comp_onBetti, h, id_onBetti,
    LinearMap.toMatrix_id]

def period : (ι → ℂ) →ₗ[ℂ] G.LieOver ℂ :=
  Fintype.linearCombination ℂ fun i => b i

omit [G.IsSmooth] [DecidableEq ι] in
lemma period_apply (x) : period G b x = ∑ i, x i • (b i : G.LieOver ℂ) := by
  rw [period, Fintype.linearCombination_apply]

omit [DecidableEq κ] in
lemma lie (f : G ⟶ H) (x) :
    f.lieOver ℂ (period G b x) =
      period H c ((mat G H b c f).castInt ℂ *ᵥ x) := by
  rw [period_apply, period_apply, map_sum]
  simp only [mulVec, dotProduct, Finset.sum_smul, castInt_apply,
    mat, LinearMap.toMatrix_apply, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_comm _ (x i), mul_smul, Int.cast_smul_eq_zsmul, ← Finset.smul_sum,
    ← Submodule.coe_smul_of_tower, ← Submodule.coe_sum, Basis.sum_repr]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord

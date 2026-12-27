module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate

/-!
# Coordinate compatibility with coef systems over Q
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord
open CategoryTheory Module _root_.Matrix Matrix GS

variable (X : GS ℚ) [X.IsSemiAV]
variable (K : Type) [Field K] [CharZero K] [Algebra K ℂ]

def bkIso : X.bc (algebraMap ℚ ℂ) ≅
    (X.bc (algebraMap ℚ K)).bc (algebraMap K ℂ) :=
  X.bcEq (IsScalarTower.algebraMap_eq ℚ K ℂ)

def cofBasis : Basis X.cofShape ℤ (X.bc (algebraMap ℚ K)).betti :=
  X.cofBasis.map (latticeEquiv (bkIso X K))

def cofLie : X.LieOver ℂ ≃ₗ[ℂ] (X.bc (algebraMap ℚ K)).LieOver ℂ :=
  lieEquiv (bkIso X K)

lemma cofBasis_val (i) :
    (cofBasis X K i).val = cofLie X K (X.perCol i) := by
  rw [← X.cofBasis_apply, cofBasis, Basis.map_apply]; rfl

lemma cofLie_per (x) :
    cofLie X K (X.per x) = period _ (cofBasis X K) x := by
  rw [period_apply, per, OneMotive.per_apply, map_sum]
  simp only [map_smul, cofBasis_val]

variable {K} (η : AlgebraicClosure K →ₐ[K] ℂ)
variable (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
variable (h : ∀ x, η (i x) = qbarComplex x) (ℓ : Nat.Primes)

lemma tateCof_single (j : X.cofShape) (n : ℕ) :
    X.mapPts qbarComplex (X.tateCofEquiv ℓ (Pi.single j 1) n) =
      X.expOver ℂ (((ℓ.val : ℂ) ^ n)⁻¹ • X.perCol j) := by
  have ha : Pi.single j 1 = fun k => ((Pi.single j 1 : X.cofShape → ℤ) k : ℤ_[ℓ]) := by
    funext k; simp [Pi.single_apply]
  rw [ha, tateCofEquiv_int, tpCof_apply, OneMotive.map_endpoint,
    OneMotive.perZ_single, one_smul, Nat.cast_pow]

omit [X.IsSemiAV] in
private lemma bkIso_app {f : ℚ →+* ℂ}
    (e : algebraMap ℚ ℂ = f)
    (z : X.pts (AlgebraicClosure ℚ)) (h' : ∀ x, η (i x) = qbarComplex x) :
    (X.bcEq e).hom.app (.id ℂ) (X.mapPts qbarComplex z) =
      X.map (g := f) η.toRingHom (Subsingleton.elim _ _) (X.mapPts i z) := by
  subst f
  have eq : qbarComplex = (η.restrictScalars ℚ).comp i := AlgHom.ext fun x => (h' x).symm
  change X.mapPts qbarComplex z =
    X.mapPts (η.restrictScalars ℚ) (X.mapPts i z)
  rw [eq, mapPts_mapPts]

include h
lemma resTp_cof_single (j) :
    X.resTp ℓ i (X.tateCofEquiv ℓ (Pi.single j 1)) =
      (X.bc (algebraMap ℚ K)).bettiT η ℓ (cofBasis X K j) := by
  refine Tate.ext fun n => (X.bc (algebraMap ℚ K)).mapPts_injective η ?_
  rw [bettiT_apply, cofBasis_val, ← map_smul, resTp_apply]
  refine (bkIso_app X η i (IsScalarTower.algebraMap_eq ℚ K ℂ) _ h).symm.trans ?_
  rw [tateCof_single]
  exact (bkIso X K).hom.app_exp _

lemma rhoZ_cof (g) :
    (rhoZ _ (cofBasis X K) η ℓ g).val = X.cof.act ℓ (GalAbs.restrict i g) := by
  refine rhoZ_val_eq _ _ _ _ _ _
    ((X.tateCofEquiv ℓ).trans (X.resTp ℓ i).toLinearEquiv)
    (resTp_cof_single X η i h ℓ) (fun x => ?_)
  rw [LinearEquiv.trans_apply, tateCofEquiv_act]
  exact LinearMap.congr_fun ((X.resTp ℓ i).isIntertwining' g) (X.tateCofEquiv ℓ x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BettiCoord

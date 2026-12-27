module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Multiplicity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EndMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TateCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonWeilTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Twist.Coind

/-!
# Coefficient endomorphisms and restriction of scalars

Transport through restriction of scalars, including compatibility with the coordinate
models (coinduction; in the base-changed case Galois labels).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct RepNotation

namespace BSD.Common.GS

variable {K L : Type} [Field K] [Field L] [Algebra K L]

section Res

variable (K) (X : GS L) [HasRes K X]

def resCoeff : ℂ ⊗[ℤ] End X →ₐ[ℂ] ℂ ⊗[ℤ] End (X.res K) :=
  endMapAlg (resMap K) rfl (fun _ _ => rfl)

def resPoints : ℂ ⊗[ℤ] (X.res K).pts K ≃ₗ[ℂ] ℂ ⊗[ℤ] X.pts L :=
  LinearEquiv.baseChange ℤ ℂ _ _ (X.resPts K).toIntLinearEquiv

theorem resPoints_resCoeff (e : ℂ ⊗[ℤ] End X) (v) :
    X.resPoints K ((X.res K).ptAction ℂ (algebraMap K K) (X.resCoeff K e) v) =
      X.ptAction ℂ (algebraMap L L) e (X.resPoints K v) := by
  refine endMap_comm (resMap K)
    (ptRealization ℂ (algebraMap L L)) (ptRealization ℂ (algebraMap K K))
    (X.resPoints K).toLinearMap ?_ e v
  intro f y
  induction y with
  | add _ _ hi hj => simp only [map_add, hi, hj]
  | tmul x y => exact congrArg (TensorProduct.tmul ℤ x) (resPts_resMap f y)

variable {K} [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

theorem resCoindVpC_resCoeff (e : ℂ ⊗[ℤ] End X) (v) (g : GalAbs K) :
    (X.resCoindVpC ℓ i ((X.res K).actVpC ℓ (X.resCoeff K e) v)).val g =
      X.actVpC ℓ e ((X.resCoindVpC ℓ i v).val g) := by
  refine endMap_comm (resMap K) (vpcCoeff ℓ) (vpcCoeff ℓ)
    (LinearMap.proj g ∘ₗ (Submodule.subtype _) ∘ₗ (X.resCoindVpC ℓ i).toLinearEquiv.toLinearMap)
    ?_ e v
  exact fun f => resCoindVpC_resMap ℓ i f g

theorem projρVC_resCoeff {e : ℂ ⊗[ℤ] End X} (he : IsIdempotentElem e) :
    Nonempty ((X.res K).projρVC ℓ (X.resCoeff K e) ≃ᵣ
      (X.projρVC ℓ e).coind (GalAbs.restrict i).toMonoidHom) :=
  Twist.equiv_coind_range (X.resCoindVpC ℓ i) _ _ _ _ (X.resCoindVpC_resCoeff ℓ i e)
    (he.map (X.actVpC ℓ))

end Res

section Label

variable (L) (Y : GS K) [HasRes K (Y.bc (algebraMap K L))]

local notation "η" => algebraMap K L
local notation "X" => Y.bc η
local notation "W" => res K X

def bcResEnd : (Y ⟶ Y) →+ (W ⟶ W) where
  toFun u := resMap K (u.bc η)
  map_zero' := rfl
  map_add' _ _ := rfl

def bcResCoeff : ℂ ⊗[ℤ] End Y →ₐ[ℂ] ℂ ⊗[ℤ] End W :=
  endMapAlg (Y.bcResEnd L) rfl (fun _ _ => rfl)

theorem bcResCoeff_tmul (x : ℂ) (u : End Y) :
    Y.bcResCoeff L (x ⊗ₜ u) = x ⊗ₜ forgetEnd.symm (resMap K ((forgetEnd u).bc η)) := rfl

/-- The multiplicative function on the finite group combining the label action and
the transported projection. -/
def labelCoeff (e : ℂ ⊗[ℤ] End Y) (g : Gal(L/K)) : ℂ ⊗[ℤ] End W :=
  Y.bcResCoeff L e * ((1 : ℂ) ⊗ₜ Y.resLabel L g)

theorem resLabel_comm (e : ℂ ⊗[ℤ] End Y) (g : Gal(L/K)) :
    Commute ((1 : ℂ) ⊗ₜ Y.resLabel L g) (Y.bcResCoeff L e) := by
  induction e with
  | add _ _ hi hj => rw [map_add]; exact hi.add_right hj
  | tmul x u =>
    rw [bcResCoeff_tmul]
    unfold Commute SemiconjBy
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    congr 1
    exact Y.resMap_resLabel (forgetEnd u) g

theorem labelCoeff_mul {e : ℂ ⊗[ℤ] End Y} (he : IsIdempotentElem e) (g h : Gal(L/K)) :
    Y.labelCoeff L e g * Y.labelCoeff L e h = Y.labelCoeff L e (g * h) := by
  unfold labelCoeff
  rw [mul_assoc, (Y.resLabel_comm L e g).left_comm, ← mul_assoc, ← map_mul, he,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]

def labelPoints : ℂ ⊗[ℤ] (W).pts K ≃ₗ[ℂ] ℂ ⊗[ℤ] Y.pts L := (X).resPoints K

theorem labelPoints_bcResCoeff (e : ℂ ⊗[ℤ] End Y) (v) :
    Y.labelPoints L ((W).ptAction ℂ (algebraMap K K) (Y.bcResCoeff L e) v) =
      Y.ptAction ℂ η e (Y.labelPoints L v) := by
  refine endMap_comm (Y.bcResEnd L)
    (ptRealization ℂ η) (ptRealization ℂ (algebraMap K K))
    (Y.labelPoints L).toLinearMap ?_ e v
  intro f y
  induction y with
  | add _ _ hi hj => simp only [map_add, hi, hj]
  | tmul x y => exact congrArg (TensorProduct.tmul ℤ x) (resPts_resMap (f.bc η) y)

theorem labelPoints_resLabel (g : Gal(L/K)) (v) :
    Y.labelPoints L ((W).ptAction ℂ (algebraMap K K) ((1 : ℂ) ⊗ₜ Y.resLabel L g) v) =
      Y.ptsRep ℂ L g (Y.labelPoints L v) := by
  induction v with
  | add _ _ hi hj => simp only [map_add, hi, hj]
  | tmul x y =>
    rw [ptAction_tmul_tmul, one_mul]
    exact congrArg (TensorProduct.tmul ℤ x) (Y.resPts_resLabel g y)

theorem labelPoints_labelCoeff (e : ℂ ⊗[ℤ] End Y) (g : Gal(L/K)) (v) :
    Y.labelPoints L ((W).ptAction ℂ (algebraMap K K) (Y.labelCoeff L e g) v) =
      Y.ptAction ℂ η e (Y.ptsRep ℂ L g (Y.labelPoints L v)) := by
  rw [labelCoeff, map_mul, Module.End.mul_apply, labelPoints_bcResCoeff, labelPoints_resLabel]

variable {L} [FiniteDimensional K L] [IsGalois K L]
variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
variable (i : L →ₐ[K] AlgebraicClosure K)

theorem labelsVpC_bcResCoeff (e : ℂ ⊗[ℤ] End Y) (h : Gal(L/K)) (v) :
    Y.labelsVpC ℓ i ((W).actVpC ℓ (Y.bcResCoeff L e) v) h =
      Y.actVpC ℓ e (Y.labelsVpC ℓ i v h) := by
  refine endMap_comm (Y.bcResEnd L) (vpcCoeff ℓ) (vpcCoeff ℓ)
    (LinearMap.proj h ∘ₗ (Y.labelsVpC ℓ i).toLinearMap) ?_ e v
  exact fun f => labelsVpC_resMap ℓ i f h

theorem labelsVpC_labelCoeff (e : ℂ ⊗[ℤ] End Y) (g : Gal(L/K)) (v) (h : Gal(L/K)) :
    Y.labelsVpC ℓ i ((W).actVpC ℓ (Y.labelCoeff L e g) v) h =
      Y.actVpC ℓ e (Y.labelsVpC ℓ i v (h * g)) := by
  rw [labelCoeff, map_mul, Module.End.mul_apply, labelsVpC_bcResCoeff, actVpC_tmul, one_smul,
    labelsVpC_resLabel]

end Label

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer

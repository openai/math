module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.TwistDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeilComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Column.Transpose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Adjointness for dual projection

Transposing the column trick on both the Tate and the point side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct RepNotation

namespace AV

variable {K : Type} [Field K]
variable (A : AV K)

section

variable {R : Type*} [CommRing R]

theorem dualCoeff_tmul (x : R) (f : End A.toGS) :
    A.dualCoeff (x ⊗ₜ f) = x ⊗ₜ forgetEnd.symm (dualHom (forgetEnd f)) := by
  rw [dualCoeff, endMap_tmul, dualAddHom_apply]

theorem dualCoeff_one : A.dualCoeff (R := R) 1 = 1 :=
  endMap_one _ (by simp)

theorem dualCoeff_mul (u v : R ⊗[ℤ] End A.toGS) :
    A.dualCoeff (u * v) = A.dualCoeff v * A.dualCoeff u :=
  endMap_mul_rev _ (by simp) _ _

theorem dualCoeff_idem {u : R ⊗[ℤ] End A.toGS} (h : IsIdempotentElem u) :
    IsIdempotentElem (A.dualCoeff u) := by rw [IsIdempotentElem, ← dualCoeff_mul, h]

end

variable (e : ℂ ⊗[ℤ] End A.toGS)

section

variable [CharZero K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

omit [CharZero K] in
private theorem transpose_weil (x y) :
    A.weilVC ℓ (A.dual.actVpC ℓ (A.dualCoeff e) y) x =
      A.weilVC ℓ y (A.actVpC ℓ e x) := by
  induction e with
  | add _ _ hi hj => simp only [map_add, LinearMap.add_apply, hi, hj]
  | tmul z f =>
    rw [dualCoeff_tmul, GS.actVpC_tmul, GS.actVpC_tmul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      map_smul]
    exact congrArg (z • ·) (weilVC_adj ℓ (forgetEnd f) y x).symm

theorem projρVC_dualCoeff (he : IsIdempotentElem e) :
    Nonempty (A.dual.projρVC ℓ (A.dualCoeff e) ≃ᵣ (A.projρVC ℓ e).linHom ((GS.Gm K).ρVC ℓ)) := by
  refine ⟨.ofLinearEquiv (Column.pairing (he.map (A.actVpC ℓ)) _ (A.weilVCEquiv ℓ)
    (fun y x => A.transpose_weil e ℓ x y)) ?_⟩
  intro γ y
  refine LinearMap.ext fun x => ?_
  change A.weilVC ℓ (A.dual.ρVC ℓ γ y) x =
    (GS.Gm K).ρVC ℓ γ (A.weilVC ℓ y (A.ρVC ℓ γ⁻¹ x))
  rw [← A.weilVC_gal, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

end

section

variable [NumberField K]
local notation "η" => algebraMap K K

private theorem transpose_point [Places K] (x y) :
    A.heightPair η ℂ (A.ptAction ℂ η e x) y =
      A.heightPair η ℂ x (A.dual.ptAction ℂ η (A.dualCoeff e) y) := by
  induction e with
  | add _ _ hi hj => simp only [map_add, LinearMap.add_apply, hi, hj]
  | tmul =>
    induction x with
    | add _ _ hi hj => simp only [map_add, LinearMap.add_apply, hi, hj]
    | tmul =>
      induction y with
      | add _ _ hi hj => simp only [map_add, hi, hj]
      | tmul =>
        rw [dualCoeff_tmul, GS.ptAction_tmul_tmul, GS.ptAction_tmul_tmul,
            heightPair_tmul_tmul, heightPair_tmul_tmul, height_adj,
            AddEquiv.apply_symm_apply]
        ring

attribute [local instance] fg

theorem projRank_dualCoeff (he : IsIdempotentElem e) :
    A.dual.projRank (A.dualCoeff e) = A.projRank e := by
  let := Places.canonical K
  refine (Column.pairing (he.map (A.ptAction ℂ η)) _
    (A.heightPair η ℂ).flip.toPerfPair
    (fun y x => (A.transpose_point e x y).symm)).finrank_eq.trans ?_
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  rfl

end
end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

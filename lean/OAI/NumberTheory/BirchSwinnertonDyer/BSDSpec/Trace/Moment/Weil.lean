module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeilComplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilLaws

/-! # Polarization pairing and geometric adjunction -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian BSD BSD.Common CategoryTheory
open scoped TensorProduct

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K

open GS AV
variable {A : AV K} (ℓ : Nat.Primes)

private lemma adjT (f : A.HomOver A.toGS Ω)
    (y : A.dual.Tp ℓ) (x : A.Tp ℓ) :
    A.weilT ℓ y (onT ℓ f x) = A.weilT ℓ (onT ℓ (dualOver f) y) x := by
  refine Tate.ext fun n => Gm.unit.injective ?_
  rw [unit_weilT, unit_weilT]
  exact Biext.IsAdjoint.weil (f := RingHom.id Ω) (dualOver_isAdjoint f)
    (x.pow_smul n) (y.pow_smul n)

variable [Algebra ℚ_[ℓ] ℂ]

private lemma weil_col (y : A.dual.Tp ℓ) (x : A.Tp ℓ) :
    A.weilVC ℓ (col ℓ y) (col ℓ x) = col ℓ (A.weilT ℓ y x) := by
  simp only [col, weilVC_tmul_tmul, weilV_tmul_tmul, one_mul]

private lemma adjV (f : A.HomOver A.toGS Ω)
    (y : A.dual.VpC ℓ) (x : A.VpC ℓ) :
    A.weilVC ℓ y (onV ℓ f x) =
      A.weilVC ℓ (onV ℓ (dualOver f) y) x := by
  induction y using col_induction ℓ with
  | add _ _ e g => simp only [map_add, LinearMap.add_apply, e,g]
  | smul _ _ e => simp only [map_smul, LinearMap.smul_apply, e]
  | col =>
    induction x using col_induction ℓ with
    | add _ _ e g => simp only [map_add,e,g]
    | smul _ _ e => simp only [map_smul,e]
    | col => rw [onV_col, onV_col, weil_col, weil_col, adjT]

namespace Polar

variable [CharZero K]
variable (K) in
def scale : (Gm K).VpC ℓ ≃ₗ[ℂ] ℂ :=
  ((Gm.genV (Gm.exists_gen K ℓ).choose_spec).symm.baseChange _ _ _ _).trans
    (TensorProduct.AlgebraTensorModule.rid _ _ _)

variable (p : Polar A)

/-- Alternating pairing from p, choosing a Tate-twist basis
(and using the convention below for sign). -/
def form : A.VpC ℓ ≃ₗ[ℂ] Module.Dual ℂ (A.VpC ℓ) :=
  (LinearEquiv.ofBijective _ (p.isog.bijective_onVpC ℓ)).trans
    ((A.weilVCEquiv ℓ).trans (scale K ℓ).congrRight)

lemma form_apply (x y : A.VpC ℓ) :
    p.form ℓ x y = scale K ℓ (A.weilVC ℓ (p.u.onVpC ℓ x) y) := rfl

lemma skew (x y : A.VpC ℓ) :
    p.form ℓ x y = -p.form ℓ y x := by
  rw [form_apply, form_apply, p.pol.weilVC_skew ℓ, map_neg]

lemma form_gal (g : Galois K) (x y : A.VpC ℓ) :
    p.form ℓ (A.ρVC ℓ g x) (A.ρVC ℓ g y) =
      cyclo K ℓ g * p.form ℓ x y := by
  rw [form_apply, form_apply, onVpC_intertwines, weilVC_gal, Gm.ρVC_cyc, map_smul]
  rfl

lemma adjoint (u : Room A.toGS A.toGS Ω ℂ) (x y : A.VpC ℓ) :
    p.form ℓ (evalGeom ℓ u x) y =
      p.form ℓ x (evalGeom ℓ (p.rose Ω ℂ u) y) := by
  rw [skew, skew ℓ p x, form_apply, form_apply]
  congr 2
  induction u using _root_.TensorProduct.inductionOn with
  | add _ _ e f => simp only [map_add, LinearMap.add_apply, e, f]
  | tmul z f =>
    have hpost := evalGeom_post ℓ (p.rose Ω ℂ (z ⊗ₜ f)) p.u
    rw [← post_apply p.isog, post_rose_tmul, evalGeom_tmul,
      onV_comp, onV_base] at hpost
    rw [← LinearMap.comp_apply (p.u.onVpC ℓ), ← hpost, evalGeom_tmul]
    simp only [LinearMap.smul_apply, map_smul, LinearMap.comp_apply, adjV]

end Polar

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame

/-!
# The complex representations in the marking
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark
open BSD Common CategoryTheory Abelian _root_.Matrix Matrix

open Module

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
variable (A : AV K) {η : AlgebraicClosure K →ₐ[K] ℂ} (M : Mark A.spec η)
variable (v : View)

def basisC : Basis (Fin M.n) ℂ (A.VpC v.ℓ) :=
  Algebra.TensorProduct.basis ℂ (Algebra.TensorProduct.basis ℚ_[v.ℓ]
    (BettiCoord.T _ (bettiBasis A M.b M.periods) η v.ℓ))

lemma rho_val (g) :
    (M.rho v g).val = LinearMap.toMatrix (basisC A M v) (basisC A M v) (A.ρVC v.ℓ g) := by
  change (M.rhoZ v.ℓ g).val.map v.z = LinearMap.toMatrix _ _
    (((A.ρT v.ℓ g).baseChange ℚ_[v.ℓ]).baseChange ℂ)
  rw [← rhoZ_eq, basisC, LinearMap.toMatrix_baseChange,
    LinearMap.toMatrix_baseChange]
  rfl

lemma coord_action (g x) :
    (M.rho v g).val *ᵥ (basisC A M v).equivFun x =
      (basisC A M v).equivFun (A.ρVC v.ℓ g x) := by
  rw [rho_val]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ _

omit [CharZero K]
variable {X : Points K} (m : Mark X η)

lemma det_ne_zero : m.formC.det ≠ 0 := by
  change ((Int.castRingHom ℂ).mapMatrix m.form).det ≠ 0
  rw [← RingHom.map_det]
  simpa using m.nondeg

lemma scale (g) :
    (m.rho v g).valᵀ * m.formC * (m.rho v g).val = cyclo K v.ℓ g • m.formC := by
  have h := congrArg (fun a => Matrix.map a v.z) (m.simil v.ℓ g)
  have eq : (m.form.map (Int.castRingHom ℤ_[v.ℓ])).map v.z = m.formC := by
    ext; simp [formC]
  rw [Matrix.map_mul, Matrix.map_mul, eq] at h
  refine h.trans ?_
  ext
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, _root_.map_mul]
  rw [← eq, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Mark

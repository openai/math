module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Summand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res

/-!
# Base change of the representation
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Abelian Trace BSD BSD.Common
open scoped TensorProduct RepNotation

variable {K : Type} [Field K] [CharZero K] (A : AV ℚ)
  (e : A.spec.Coeff) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

private def ac (k L : Type) [Field k] [Field L] [Algebra k L] :
    AlgebraicClosure k →ₐ[k] AlgebraicClosure L := IsAlgClosed.lift

public lemma exists_restrict : ∃ r : Galois K →* Galois ℚ, Restricts r :=
  let i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := ac ℚ K
  ⟨(GalAbs.restrict i).toMonoidHom, i, fun g x => (GalAbs.restrict_apply i g x).symm⟩

private lemma restrict_eq {r : Galois K →* Galois ℚ} (hr : Restricts r) :
    ∃ i, r = (GalAbs.restrict i).toMonoidHom := by
  obtain ⟨j,hj⟩ := hr
  let i := j.toRatAlgHom
  exact ⟨i, MonoidHom.ext fun g => AlgEquiv.ext fun x => j.injective <|
    (hj g x).symm.trans (GalAbs.restrict_apply i g x).symm⟩

private lemma transport (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) (x) :
    let B := A.toGS.bc (algebraMap ℚ K)
    A.resVpC ℓ i (A.actVpC ℓ (coeffEquiv _ e) x) =
      B.actVpC ℓ (coeffEquiv B (over A.spec K e)) (A.resVpC ℓ i x) := by
  intro B
  induction e using _root_.TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add, LinearMap.add_apply, h, k]
  | tmul z f =>
    let g : End B.spec := f.bc _
    have h : over A.spec K (z ⊗ₜ f) = (z ⊗ₜ g : B.spec.Coeff) := rfl
    rw [h,
      coeffEquiv_tmul, coeffEquiv_tmul, GS.actVpC_tmul, GS.actVpC_tmul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    exact congrArg _ (A.resVpC_natural ℓ i _ x)

public lemma model_bc {r : Galois K →* Galois ℚ} (hr : Restricts r) :
    ((model A e ℓ).pull r).Iso
      (model (A.bc (algebraMap ℚ K)) (over A.spec K e) ℓ) := by
  obtain ⟨i,rfl⟩ := restrict_eq hr
  unfold model
  rw [Rho.pull_dual]
  apply Rho.Iso.dual
  let j := A.resVpC ℓ i
  let f := rangeCongr j.toLinearEquiv (transport A e ℓ i)
  exact ⟨.ofLinearEquiv f fun g x => Subtype.ext (j.comm g x.val)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

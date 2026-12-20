module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Square kernel size

For a square integer matrix M of nonzero determinant, on an abelian group G
whose n-torsion has order |n|^d, the M-kernel has order |det(M)|^d.
We use this with d=2 to get the kernel size for a change of elliptic variables.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Module Submodule

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

omit [Fintype ι] [DecidableEq ι] in
private theorem zero_iff {M : Type*} [AddCommGroup M] (b : Basis ι ℤ M) (f : M →ₗ[ℤ] G) :
    f = 0 ↔ ∀ i, f (b i) = (0 : M →ₗ[ℤ] G) (b i) :=
  ⟨fun h => by rw [h]; exact fun _ => rfl, fun h => b.ext h⟩

variable {d : ℕ} (hG : ∀ n : ℤ, n ≠ 0 → Nat.card {x : G // n • x = 0} = n.natAbs ^ d)
include hG

omit [DecidableEq ι] in
private theorem card_ann {M : Type*} [AddCommGroup M]
    (b : Basis ι ℤ M) (N : Submodule ℤ M) (h : finrank ℤ N = finrank ℤ M) :
    Nat.card {f : M →ₗ[ℤ] G // f.comp N.subtype = 0} = Nat.card (M ⧸ N) ^ d := by
  let a := smithNormalFormCoeffs b h
  let t := smithNormalFormTopBasis b h
  have iff (x : ι → G) : (∀ i, a i • x i = 0) ↔ (t.constr ℤ x).comp N.subtype = 0 := by
    rw [zero_iff (smithNormalFormBotBasis b h)]
    simp only [LinearMap.comp_apply, coe_subtype, smithNormalFormBotBasis_def,
      map_smul, t, Basis.constr_basis, LinearMap.zero_apply, a]
  let e : {x : ι → G // ∀ i, a i • x i = 0} ≃ {f : M →ₗ[ℤ] G // f.comp N.subtype = 0} :=
    (t.constr ℤ).toEquiv.subtypeEquiv iff
  let e' : {x : ι → G // ∀ i, a i • x i = 0} ≃ (∀ i, {x : G // a i • x = 0}) :=
    ⟨fun x i => ⟨_, x.property i⟩, fun y => ⟨_, fun i => (y i).property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e.symm, Nat.card_congr e',
     Nat.card_congr (quotientEquivPiZMod N b h).toEquiv,
     Nat.card_pi, Nat.card_pi, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.card_zmod]
  exact hG _ (smithNormalFormCoeffs_ne_zero b h i)

public theorem card_integer_matrix_ker (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    Nat.card {x : ι → G // ∀ i, ∑ j, A i j • x j = 0} = A.det.natAbs ^ d := by
  let b := Pi.basisFun ℤ ι
  let f := Matrix.toLin' A.transpose
  have hf : Function.Injective f :=
    Matrix.mulVec_injective_iff.mpr
      (Matrix.linearIndependent_cols_of_det_ne_zero (by rwa [Matrix.det_transpose]))
  let N := LinearMap.range f
  let e : (ι → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective f hf
  have det : Nat.card ((ι → ℤ) ⧸ N) = A.det.natAbs := calc
    _ = (LinearMap.det f).natAbs := (natAbs_det_equiv N e).symm
    _ = _ := by rw [LinearMap.det_toLin', Matrix.det_transpose]
  rw [← det, ← card_ann hG b N e.symm.finrank_eq]
  refine Nat.card_congr ((b.constr ℤ).toEquiv.subtypeEquiv ?_)
  intro x
  rw [zero_iff (b.map e)]
  apply forall_congr'
  intro i
  rw [LinearMap.comp_apply, Basis.map_apply]
  change _ ↔ b.constr ℤ x (f (b i)) = 0
  simp [b,f,Matrix.toLin'_apply,Matrix.mulVec_single]

end OAI.NumberTheory.BSD.RADCOM

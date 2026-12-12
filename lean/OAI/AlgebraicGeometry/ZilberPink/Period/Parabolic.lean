module

public import OAI.AlgebraicGeometry.ZilberPink.Period.OrbitRank
public import OAI.NumberTheory.Transcendence.Groups.Hodge.System

/-!
# Parabolic as a Hodge step

Identifies the filtration-preserving endomorphisms with F⁰ of End.
Includes code adaptation from the OpenAI Periods release
`PeriodRelations.Adelic.FrobFilteredProof` (`fil_complex`),
here modified for plain MHS. As throughout,
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups Matrix

open scoped Kronecker

variable {n : Type}

@[expose] def vectorize : Matrix n n ℂ ≃ₗ[ℂ] (n × n → ℂ) where
  toFun := vec
  invFun x := of fun i j => x (j,i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DecidableEq n] [Fintype n]
variable (M : MHS n)

theorem parabolic_iff (T : Matrix n n ℂ) :
    T ∈ parabolic M.F ↔ T.vec ∈ (M.dual.tens M).F 0 := by
  let S := (M.dual.tens M).F 0
  constructor
  · intro h
    have le : S ≤ S.comap (((1 : Matrix n n ℂ) ⊗ₖ T).mulVecLin) := by
      unfold S
      rw [MHS.tens_F]
      apply convSub_le
      intro i j e
      rw [← e, Submodule.map₂_le]
      intro a ha b hb
      rw [Submodule.mem_comap, mulVecLin_apply, kronecker_mulVec_vecTensor, one_mulVec]
      exact apply_mem_convSub _ ha (h _ _ hb)
    have id : M.IsHom M 1 := MHS.sys_isHom.mp M.sys.isHom_id
    have v := le (MHS.isHodge_vec_iff.mpr id).2.2
    rwa [Submodule.mem_comap, mulVecLin_apply, kronecker_mulVec_vec,
      transpose_one, Matrix.mul_one, Matrix.mul_one] at v
  · suffices S ≤ (parabolic M.F).comap vectorize.symm.toLinearMap from fun ht => this ht
    unfold S
    rw [MHS.tens_F]
    apply convSub_le
    intro i j e
    rw [Submodule.map₂_le, MHS.dual_F]
    intro a ha b hb q v hv
    have r : vectorize.symm.toLinearMap (vecTensor a b) *ᵥ v = (a ⬝ᵥ v) • b := by
      ext k
      change (∑ x, a x * b k * v x) = _ * _
      rw [dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..
    rw [r]
    by_cases h : q ≤ j
    · exact (M.F _).smul_mem _ (M.opposed.antiF h hb)
    · rw [mem_dotPerp.mp ha _ (M.opposed.antiF (by omega) hv), zero_smul]
      exact zero_mem _

end OAI.AlgebraicGeometry.ZilberPink.Period

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.FlagSystems
public import OAI.AlgebraicGeometry.ZilberPink.Period.Tensor
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality
import OAI.AlgebraicGeometry.ZilberPink.Period.LieAction

/-! # Connection operations and horizontality -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open MatrixApprox OAI.AlgebraicGeometry.ZilberPink.Period

variable {K : Type} [Field K] [CharZero K]
variable {I J L : Type}

def cPlus (a : Coeff K I) (b : Coeff K J) : Coeff K (I ⊕ J) :=
  fun D => fromBlocks (a D) 0 0 (b D)

def cTensor [DecidableEq I] [DecidableEq J] (a : Coeff K I) (b : Coeff K J) :
    Coeff K (I × J) :=
  fun D => cross (a D) (b D)

def cDual (a : Coeff K I) : Coeff K I := fun D => -(a D)ᵀ

variable [Fintype I] [Fintype J] [Fintype L]
variable {a : Coeff K I} {b : Coeff K J} {c : Coeff K L}

lemma horizontal_iff {f : Matrix J I K} :
    Horizontal a b f ↔ ∀ D v, covK b D (f *ᵥ v) = f *ᵥ covK a D v := by
  classical
  refine ⟨fun h => h.covK_mulVec, fun h D => ext_of_mulVec_single ?_⟩
  suffices ∀ v, (b D * f + f.map D) *ᵥ v = (f * a D) *ᵥ v from
    fun _ => this _
  intro v
  specialize h D v
  unfold covK at h
  rw [cov_apply, cov_apply, deriv_mulVec, mulVec_add, add_assoc] at h
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, add_comm]
  exact add_left_cancel h

lemma horizontal_mul {g : Matrix L J K} {f : Matrix J I K}
    (hg : Horizontal b c g) (hf : Horizontal a b f) : Horizontal a c (g * f) :=
  horizontal_iff.mpr fun _ _ => by
    rw [← mulVec_mulVec, hg.covK_mulVec, hf.covK_mulVec, mulVec_mulVec]

lemma horizontal_sub {f g : Matrix J I K} (hf : Horizontal a b f) (hg : Horizontal a b g) :
    Horizontal a b (f - g) :=
  horizontal_iff.mpr fun _ _ => by
    rw [sub_mulVec, sub_mulVec, map_sub, hf.covK_mulVec, hg.covK_mulVec]

variable (a b)

lemma horizontal_zero : Horizontal a b 0 :=
  horizontal_iff.mpr fun _ _ => by rw [zero_mulVec, zero_mulVec, map_zero]

variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

lemma horizontal_one : Horizontal a a 1 :=
  horizontal_iff.mpr fun _ _ => by rw [one_mulVec, one_mulVec]

omit [DecidableEq J] in
lemma horizontal_fst : Horizontal (cPlus a b) a (matFst I J K) := by
  rw [horizontal_iff]
  intro D v
  rw [matFst_mulVec, matFst_mulVec]
  ext i
  simp [covK, cov_apply, cPlus, mulVec, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq I] in
lemma horizontal_snd : Horizontal (cPlus a b) b (matSnd I J K) := by
  rw [horizontal_iff]
  intro D v
  rw [matSnd_mulVec, matSnd_mulVec]
  ext i
  simp [covK, cov_apply, cPlus, mulVec, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq J] in
lemma horizontal_inl : Horizontal a (cPlus a b) (matInl I J K) := by
  rw [horizontal_iff]
  intro D v
  rw [matInl_mulVec, matInl_mulVec]
  funext i
  cases i <;> simp [covK, cov_apply, cPlus, mulVec, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq I] in
lemma horizontal_inr : Horizontal b (cPlus a b) (matInr I J K) := by
  rw [horizontal_iff]
  intro D v
  rw [matInr_mulVec, matInr_mulVec]
  funext i
  cases i <;> simp [covK, cov_apply, cPlus, mulVec, dotProduct, Fintype.sum_sum_type]

lemma cross_ev {R : Type*} [Ring R] (A : Matrix I I R) :
    matEv I R * cross A (-Aᵀ) = 0 := by
  ext i ⟨j,k⟩
  simp [matEv, matCoev, mul_apply, cross, Fintype.sum_prod_type, one_apply]
  simp [Finset.sum_add_distrib]

lemma cross_unitor {R : Type} [Ring R] (A : Matrix I I R) :
    basisMap R (Equiv.punitProd I) * cross (0 : Matrix Unit Unit R) A =
      A * basisMap R (Equiv.punitProd I) := by
  rw [basisMap_mul, mul_basisMap]
  ext i ⟨_,j⟩
  simp [cross]

lemma horizontal_ev : Horizontal (cTensor a (cDual a)) 0 (matEv I K) := by
  intro D
  rw [Pi.zero_apply, Matrix.zero_mul, zero_add, cTensor, cDual, cross_ev]
  ext i ⟨j,k⟩
  simp [matEv, matCoev, one_apply, apply_ite D]

lemma horizontal_unitor : Horizontal (cTensor (0 : Coeff K Unit) a) a
    (basisMap K (Equiv.punitProd I)) := by
  intro D
  rw [cTensor, Pi.zero_apply, cross_unitor, add_eq_left]
  ext
  simp [basisMap_apply, apply_ite D]

variable {a b} (c)

lemma horizontal_tensor_one {f : Matrix J I K} (hf : Horizontal a b f) :
    Horizontal (cTensor a c) (cTensor b c) (f ⊗ₖ (1 : Matrix L L K)) := by
  intro D
  have e : (f ⊗ₖ (1 : Matrix L L K)).map D = f.map D ⊗ₖ (1 : Matrix L L K) := by
    ext
    simp [kroneckerMap_apply, one_apply, apply_ite D]
  rw [e]
  simp only [cTensor, cross_eq, Matrix.add_mul, Matrix.mul_add,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← hf D, add_kronecker]
  abel

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

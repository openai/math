module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Mixed

/-!
# Scalar sums

Scalar and vector triangle inequality in logs; matrix-vector API and Cauchy-Schwarz.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical

namespace Tariff

variable {K X : Type} [Field K] (C : Tariff K)

lemma uncharge_soft_arch [Fintype X] (h : C.arch) (f : X → WithBot ℝ) :
    C.uncharge (soft C.c f) = Real.sqrt (∑ x, (C.uncharge (f x)) ^ 2) := by
  calc
    _ = Real.sqrt (C.uncharge (soft C.c f) ^ 2) :=
      (Real.sqrt_sq (C.uncharge_nonneg _)).symm
    _ = _ := by rw [← C.expBot_c h, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft (C.c_pos h).ne']; simp_rw [C.expBot_c h]

lemma scalar_sum [Fintype X] (f : X → K) :
    C.scalar (∑ x, f x) ≤ soft (C.c + C.c) (fun x => C.scalar (f x)) := by
  by_cases h : C.arch
  · rw [C.c_arch h, add_halves, ← C.uncharge_strictMono.le_iff_le, C.uncharge_scalar,
      C.uncharge_soft]
    simpa only [C.uncharge_scalar] using C.abv.sum_le Finset.univ f
  generalize ha : soft _ (fun x => C.scalar (f x)) = a
  have h0 (x) : C.scalar (f x) ≤ a := ha ▸
    OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft (add_nonneg C.c_nonneg C.c_nonneg) (fun x => C.scalar (f x)) x
  rw [scalar, C.charge_le (C.abv.nonneg _)]
  induction (Finset.univ : Finset X) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; exact C.uncharge_nonneg _
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (C.ultra h _ _).trans
      (max_le ((C.charge_le (C.abv.nonneg _)).mp (h0 x)) ih)

variable {I : Type} [Fintype I] [Finite X]

lemma mass_sum (f : I → X → K) :
    C.mass (∑ i, f i) ≤ soft (C.c + C.c) (fun i => C.mass (f i)) := by
  let := Fintype.ofFinite X
  simp_rw [C.mass_eq, Finset.sum_apply]
  exact (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun x => C.scalar_sum (fun i => f i x)).trans
    (soft_mix C.c_nonneg (le_add_of_nonneg_right C.c_nonneg) _)

end Tariff

section mv
variable {K X Y Z : Type} [Field K]

lemma mv_apply [Fintype X] (A : Matrix Y X K) (T : X → K) (y) :
    mv A T y = ∑ x, A y x * T x :=
  finsum_eq_sum_of_fintype _

lemma mv_eq_mulVec [Fintype X] (A : Matrix Y X K) (T : X → K) :
    mv A T = A.mulVec T :=
  funext (mv_apply A T)

@[simp] lemma mv_zero (A : Matrix Y X K) : mv A 0 = 0 := by ext; simp [mv]

@[simp] lemma zero_mv (T : X → K) : mv (0 : Matrix Y X K) T = 0 := by ext; simp [mv]

@[simp] lemma one_mv [Finite X] [DecidableEq X] (T : X → K) : mv 1 T = T := by
  let := Fintype.ofFinite X
  rw [mv_eq_mulVec, Matrix.one_mulVec]

lemma mul_mv [Finite X] [Fintype Y] (B : Matrix Z Y K) (A : Matrix Y X K) (T) :
    mv (B * A) T = mv B (mv A T) := by
  let := Fintype.ofFinite X
  simp_rw [mv_eq_mulVec, Matrix.mulVec_mulVec]

@[simp] lemma mv_single [Finite X] [DecidableEq X] (A : Matrix Y X K) (x) (a) (y) :
    mv A (Pi.single x a) y = A y x * a := by
  let := Fintype.ofFinite X
  simp [mv_apply, Pi.single_apply]

/-- Matrix application as a linear map. -/
def mvLinear [Finite X] (A : Matrix Y X K) : (X → K) →ₗ[K] (Y → K) where
  toFun := mv A
  map_add' := by
    let := Fintype.ofFinite X
    simp [mv_eq_mulVec, Matrix.mulVec_add]
  map_smul' := by
    let := Fintype.ofFinite X
    simp [mv_eq_mulVec, Matrix.mulVec_smul]

lemma mv_add [Finite X] (A : Matrix Y X K) (T U) : mv A (T + U) = mv A T + mv A U :=
  (mvLinear A).map_add ..

lemma mv_sum [Finite X] (A : Matrix Y X K) (s : Finset Z) (f : Z → X → K) :
    mv A (∑ i ∈ s, f i) = ∑ i ∈ s, mv A (f i) :=
  map_sum (mvLinear A) ..

lemma mv_smul [Finite X] (A : Matrix Y X K) (a : K) (T) : mv A (a • T) = a • mv A T :=
  (mvLinear A).map_smul ..

end mv

namespace Tariff

variable {K X Y : Type} [Field K] (C : Tariff K) [Finite X]

lemma mass_single [DecidableEq X] (x : X) (a : K) : C.mass (Pi.single x a) = C.scalar a := by
  let := Fintype.ofFinite X
  rw [mass_eq, soft_single _ x, Pi.single_eq_same]
  intro y hy; simp [hy]

lemma marks_single [DecidableEq X] (s) (x : X) (a : K) :
    C.marks s (Pi.single x a) = C.scalar a + ↑(s x) := by
  let := Fintype.ofFinite X
  rw [marks_eq, soft_single _ x, Pi.single_eq_same]
  intro y hy; simp [hy]

lemma mass_smul (a : K) (T : X → K) :
    C.mass (a • T) = C.scalar a + C.mass T := by
  let := Fintype.ofFinite X
  simp_rw [mass_eq, Pi.smul_apply, smul_eq_mul, scalar_mul, soft_const_add]

lemma mass_tmul [Finite Y] (T : X → K) (U : Y → K) :
    C.mass (tmul T U) = C.mass T + C.mass U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [mass_eq, mass_eq, mass_eq, soft_prod]
  simp_rw [tmul, scalar_mul, soft_const_add, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]

lemma mass_equiv [Finite Y] (e : X ≃ Y) (T : Y → K) : C.mass (T ∘ e) = C.mass T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [mass_eq, mass_eq]; exact OAI.NumberTheory.ExtendedRiemannHypothesis.soft_equiv _ e (fun x => C.scalar (T x))

lemma dot_bound [Fintype Y] (A T : Y → K) (s : Y → ℝ) :
    C.scalar (∑ y, A y * T y) ≤ C.marks s T + C.marks (-s) A := by
  rw [marks_eq, marks_eq]
  refine (C.scalar_sum _).trans (le_trans ?_ (soft_subadditive C.c_nonneg C.c_nonneg _ _))
  apply le_of_eq; refine soft_congr fun y => ?_
  rw [add_add_add_comm, Pi.neg_apply, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero,
    add_zero, C.scalar_mul, add_comm]

lemma mv_bound [Finite Y] (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (T : X → K) :
    C.marks t (mv A T) ≤ C.marks s T +
      C.marks (fun i : Y × X => t i.1 - s i.2) (fun i => A i.1 i.2) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [marks_eq, marks_eq (X := Y × X), soft_prod, ← soft_const_add]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun y => ?_
  rw [mv_apply]
  refine (add_le_add (C.dot_bound _ _ s) le_rfl).trans ?_
  rw [add_assoc, C.marks_eq (-s), ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  apply add_le_add le_rfl
  apply le_of_eq; refine soft_congr fun x => ?_
  rw [add_assoc, ← WithBot.coe_add, add_comm ((-s) _), sub_eq_add_neg]
  rfl

end Tariff

end OAI.NumberTheory.HeckeWeil.T

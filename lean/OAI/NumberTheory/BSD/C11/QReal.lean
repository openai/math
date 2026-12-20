module

public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
public import OAI.NumberTheory.BSD.C04.Herm.Defs

/-!
# Real restriction

Entrywise real part and real embedding for quaternionic Hermitian matrices,
and the corresponding evaluation formulas on column probes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD
variable {ι : Type*}

namespace QCol

def ofReal : (ι → ℝ) →ₗ[ℝ] QCol ι where
  toFun x := ofFun fun i => (x i : ℍ)
  map_add' x y := by ext i j : 1; simp
  map_smul' r x := by ext i j : 1; simp [Quaternion.coe_mul_eq_smul]

theorem ofReal_apply (x : ι → ℝ) (i : ι) (j) : ofReal x i j = (x i : ℍ) := rfl

theorem ofReal_injective : Function.Injective (ofReal (ι := ι)) := by
  intro x y h
  funext i
  exact congrArg (fun z : QCol ι => (z i ()).re) h

end QCol

namespace QHerm

/-- Restrict the quadratic form to real vectors. -/
def re : QHerm ι →ₗ[ℝ] Herm ι ℝ where
  toFun A :=
    ⟨Matrix.of (fun i j => (A i j).re), Matrix.ext fun i j => by
      rw [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, Matrix.of_apply]
      rw [← A.star_apply i j]
      simp⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem re_apply (A : QHerm ι) (i j : ι) : re A i j = (A i j).re := rfl

/-- Extend a real symmetric form to quaternionic vectors. -/
def ofReal : Herm ι ℝ →ₗ[ℝ] QHerm ι where
  toFun A :=
    ⟨Matrix.of (fun i j => (A i j : ℍ)), Matrix.ext fun i j => by
      rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, A.symm j i]; simp⟩
  map_add' _ _ := by ext i j : 2; simp
  map_smul' _ _ := by ext i j : 2; simp [Quaternion.coe_mul_eq_smul]

theorem ofReal_apply (A : Herm ι ℝ) (i j : ι) : ofReal A i j = (A i j : ℍ) := rfl

theorem re_ofReal (A : Herm ι ℝ) : re (ofReal A) = A := Herm.ext fun _ _ => rfl

theorem ofReal_outer (x : ι → ℝ) : ofReal (Herm.outer x) = rankOne (QCol.ofReal x) := by
  apply QHerm.ext
  ext i j : 1
  rw [ofReal_apply, Herm.outer_apply]
  simp [Matrix.mul_apply, QCol.ofReal_apply]

variable [Fintype ι]

theorem inner_ofReal (A : QHerm ι) (B : Herm ι ℝ) :
    ⟪A, ofReal B⟫ = ⟪(re A).mat, B.mat⟫ := by
  rw [← inner_m, Matrix.frobenius_inner, Matrix.frobenius_inner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Quaternion.inner_def, ofReal_apply, re_apply]
  simp [mul_comm]

theorem quad_re (A : QHerm ι) (x : ι → ℝ) :
    (re A).quad x = A.eval (QCol.ofReal x) := by
  rw [← inner_rankOne, ← ofReal_outer, inner_ofReal,
    Matrix.frobenius_inner, Herm.quad_eq]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Herm.outer_apply, star_trivial]
  rw [Real.inner_apply]
  ring

omit [Fintype ι] in
theorem re_rankOne (x : QCol ι) :
    re (rankOne x) = ∑ j, Herm.outer (fun i => ⟪qb j, x i ()⟫) := by
  ext i k
  rw [re_apply, rankOne_m, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.conjTranspose_apply, ← Quaternion.inner_def,
    ← qb.sum_inner_mul_inner, Herm.mat_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Herm.outer_apply, star_trivial, real_inner_comm (x i ())]

theorem eval_ofReal (A : Herm ι ℝ) (x : QCol ι) :
    (ofReal A).eval x = ∑ j, A.quad (fun i => ⟪qb j, x i ()⟫) := by
  rw [← rankOne_inner, inner_ofReal, re_rankOne, Herm.mat_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, ← re_ofReal A, ← inner_ofReal, quad_re, ofReal_outer, inner_rankOne]

theorem re_nonneg {A : QHerm ι} (h : 0 ≤ A) : 0 ≤ re A :=
  Herm.nonneg_iff_quad.mpr fun x => (quad_re A x).symm ▸ nonneg_iff.mp h _

theorem ofReal_nonneg {A : Herm ι ℝ} : 0 ≤ ofReal A ↔ 0 ≤ A := by
  constructor
  · intro h
    rw [← re_ofReal A]
    exact re_nonneg h
  · intro h
    rw [nonneg_iff]
    intro x
    rw [eval_ofReal]
    exact Finset.sum_nonneg fun _ _ => Herm.quad_nonneg h _

theorem PD.re {A : QHerm ι} (h : A.PD) : (re A).PD := by
  refine Herm.pd_iff_quad.mpr fun x hx => ?_
  rw [quad_re]
  exact h _ fun hx' => hx (QCol.ofReal_injective (hx'.trans (map_zero _).symm))

theorem ofReal_pd {A : Herm ι ℝ} : (ofReal A).PD ↔ A.PD := by
  constructor
  · intro h
    rw [← re_ofReal A]
    exact h.re
  · intro h x hx
    rw [eval_ofReal]
    apply Finset.sum_pos' (fun _ _ => Herm.quad_nonneg h.nonneg _)
    obtain ⟨j,hj⟩ : ∃ j, (fun i => ⟪qb j, x i ()⟫) ≠ 0 := by
      by_contra! e
      apply hx
      ext i ⟨⟩ : 1
      apply qb.repr.injective
      ext j
      rw [qb.repr_apply_apply, Matrix.zero_apply, map_zero]
      exact congrFun (e j) i
    exact ⟨j, Finset.mem_univ j, h.quad_pos hj⟩

end QHerm
end OAI.NumberTheory.BSD

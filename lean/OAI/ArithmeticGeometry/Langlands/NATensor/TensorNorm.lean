module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Nonarchimedean projective tensor norm

Scoped instances for an ultrametric projective tensor norm when the first
factor is finite-dimensional. Used for p-adic period constructions (where
scalar field ℚp). No tensor completion needed: completeness if right
factor complete.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.NATensor
open Filter Topology TensorProduct

variable {k E F : Type*} [NontriviallyNormedField k]

section Group

variable [NormedAddCommGroup E] [NormedSpace k E]
variable [NormedAddCommGroup F] [NormedSpace k F]

/-- A bound on the projective tensor norm, via finite presentations. -/
inductive Bound : E ⊗[k] F → ℝ → Prop
| tmul (x : E) (y : F) : Bound (x ⊗ₜ y) (‖x‖ * ‖y‖)
| add {x y r s} : Bound x r → Bound y s → Bound (x+y) (max r s)

theorem Bound.nonneg {x : E ⊗[k] F} {r} (h : Bound x r) : 0 ≤ r := by
  induction h with
  | tmul => exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  | add _ _ h _ => exact le_max_of_le_left h

theorem exists_bound (x : E ⊗[k] F) : ∃ r, Bound x r := by
  induction x with
  | tmul => exact ⟨_, .tmul ..⟩
  | add _ _ hx hy => exact ⟨_, hx.choose_spec.add hy.choose_spec⟩

def gauge (x : E ⊗[k] F) : ℝ := sInf {r | Bound x r}

theorem gauge_nonneg (x : E ⊗[k] F) : 0 ≤ gauge x :=
  le_csInf (exists_bound x) fun _ h => Bound.nonneg h

theorem Bound.gauge_le {x : E ⊗[k] F} {r} (h : Bound x r) : gauge x ≤ r :=
  csInf_le ⟨0, fun _ h => Bound.nonneg h⟩ h

theorem gauge_induction (x : E ⊗[k] F) {P : ℝ → Prop}
    (hc : IsClosed {r | P r}) (h : ∀ r, Bound x r → P r) : P (gauge x) :=
  closure_minimal (fun _ => h _) hc
    (csInf_mem_closure (exists_bound x) ⟨0, fun _ h => Bound.nonneg h⟩)

theorem gauge_add (x y : E ⊗[k] F) : gauge (x+y) ≤ max (gauge x) (gauge y) := by
  apply gauge_induction x (P := fun r => gauge (x+y) ≤ max r (gauge y))
    (isClosed_le continuous_const (continuous_id'.max continuous_const))
  intro r h
  apply gauge_induction y (P := fun s => gauge (x+y) ≤ max r s)
    (isClosed_le continuous_const (continuous_const.max continuous_id'))
  intro s h'
  exact (h.add h').gauge_le

theorem Bound.neg {x : E ⊗[k] F} {r} (h : Bound x r) : Bound (-x) r := by
  induction h with
  | tmul x y => simpa only [norm_neg, neg_tmul] using Bound.tmul (k := k) (-x) y
  | add _ _ hx hy => rw [neg_add]; exact hx.add hy

theorem gauge_neg (x : E ⊗[k] F) : gauge (-x) = gauge x := by
  have h (x : E ⊗[k] F) : gauge (-x) ≤ gauge x :=
    le_csInf (exists_bound x) (fun _ hx => (Bound.neg hx).gauge_le)
  exact le_antisymm (h x) (by simpa using h (-x))


scoped instance [IsUltrametricDist F] : SeminormedAddCommGroup (E ⊗[k] F) :=
  AddGroupSeminorm.toSeminormedAddCommGroup {
    toFun := gauge
    map_zero' := by
      refine le_antisymm ?_ (gauge_nonneg 0)
      simpa using (Bound.tmul (k := k) (0:E) (0:F)).gauge_le
    add_le' := fun x y => (gauge_add x y).trans
      (max_le (le_add_of_nonneg_right (gauge_nonneg _)) (le_add_of_nonneg_left (gauge_nonneg _)))
    neg' := gauge_neg
  }

variable [IsUltrametricDist F]

theorem norm_tmul_le (x : E) (y : F) : ‖x ⊗ₜ[k] y‖ ≤ ‖x‖ * ‖y‖ :=
  (Bound.tmul x y).gauge_le

scoped instance : IsUltrametricDist (E ⊗[k] F) where
  dist_triangle_max x y z := by
    simp only [dist_eq_norm]
    rw [← sub_add_sub_cancel x y z]
    exact gauge_add _ _


/-- Universal norm bound for additive maps out of the tensor. -/
theorem norm_le {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    (f : E ⊗[k] F → G) (hf : ∀ x y, f (x+y) = f x + f y)
    {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ x y, ‖f (x ⊗ₜ y)‖ ≤ c * (‖x‖ * ‖y‖))
    (x : E ⊗[k] F) : ‖f x‖ ≤ c * ‖x‖ := by
  apply gauge_induction x (P := fun r => ‖f x‖ ≤ c * r)
    (isClosed_le continuous_const (continuous_const.mul continuous_id'))
  intro r h
  induction h with
  | tmul => exact ht ..
  | add _ _ hx hy =>
    rw [hf, mul_max_of_nonneg _ _ hc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max hx hy)

scoped instance : NormedSpace k (E ⊗[k] F) where
  norm_smul_le a := norm_le (a • ·) (smul_add a) (norm_nonneg _) (fun x y => by
    rw [smul_tmul', ← mul_assoc, ← norm_smul]
    exact norm_tmul_le ..)

end Group

section Slice

variable [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]

/-- Apply a functional on the first tensor factor. -/
def slice (f : E →ₗ[k] k) : E ⊗[k] F →ₗ[k] F :=
  (TensorProduct.lid k F).toLinearMap.comp (f.rTensor F)

theorem slice_tmul (f : E →ₗ[k] k) (x : E) (y : F) :
    slice f (x ⊗ₜ y) = f x • y := rfl

theorem slice_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k E)
    (x : E ⊗[k] F) : ∑ i, b i ⊗ₜ[k] slice (b.coord i) x = x := by
  induction x with
  | add _ _ hx hy => simp only [map_add, tmul_add, Finset.sum_add_distrib, hx, hy]
  | tmul x y =>
    simp only [slice_tmul, ← smul_tmul, ← sum_tmul]
    exact congrArg (fun z => z ⊗ₜ[k] y) (b.sum_repr x)

end Slice

section Complete

variable [NormedAddCommGroup E] [NormedSpace k E]
variable [NormedAddCommGroup F] [NormedSpace k F] [IsUltrametricDist F]

theorem continuous_tmul (x : E) : Continuous (fun y : F => x ⊗ₜ[k] y) :=
  ((mk k E F x).mkContinuous ‖x‖ (norm_tmul_le x)).continuous

variable [CompleteSpace k] [FiniteDimensional k E]

theorem norm_slice_le (f : E →ₗ[k] k) (x : E ⊗[k] F) :
    ‖slice f x‖ ≤ ‖f.toContinuousLinearMap‖ * ‖x‖ :=
  norm_le (slice f) (map_add _) (norm_nonneg _)
    (fun x y => by
      rw [slice_tmul, norm_smul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (f.toContinuousLinearMap.le_opNorm x) (norm_nonneg y)) x

theorem uniformContinuous_slice (f : E →ₗ[k] k) :
    UniformContinuous (slice (F := F) f) :=
  ((slice (F := F) f).mkContinuous _ (norm_slice_le f)).uniformContinuous

scoped instance : NormedAddCommGroup (E ⊗[k] F) where
  __ := (inferInstance : SeminormedAddCommGroup (E ⊗[k] F))
  eq_of_dist_eq_zero {x y} h := by
    rw [dist_eq_norm] at h
    have hs (f : E →ₗ[k] k) : slice f (x-y) = 0 := by
      rw [← norm_le_zero_iff]
      exact (norm_slice_le ..).trans (by rw [h, mul_zero])
    rw [← sub_eq_zero, ← slice_sum (Module.finBasis k E) (x-y)]
    simp [hs]

scoped instance [CompleteSpace F] : CompleteSpace (E ⊗[k] F) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    let b := Module.finBasis k E
    choose y hy using fun i =>
      cauchySeq_tendsto_of_complete ((uniformContinuous_slice (b.coord i)).comp_cauchySeq hu)
    refine ⟨∑ i, b i ⊗ₜ y i, ?_⟩
    simpa only [Function.comp_def, slice_sum] using
      tendsto_finsetSum Finset.univ (fun i _ => (continuous_tmul (k := k) (b i)).continuousAt.tendsto.comp (hy i))

end Complete

section Ring

variable [NormedRing E] [NormedAlgebra k E]
variable [NormedRing F] [NormedAlgebra k F] [IsUltrametricDist F]
variable [CompleteSpace k] [FiniteDimensional k E]

theorem norm_mul_tmul (a : E) (b : F) (x : E ⊗[k] F) :
    ‖x * (a ⊗ₜ b)‖ ≤ ‖a‖ * ‖b‖ * ‖x‖ :=
  norm_le (· * (a ⊗ₜ b)) (fun x y => add_mul ..)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun c d => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_comm (‖a‖*_),
        mul_mul_mul_comm ‖c‖]
      exact (norm_tmul_le ..).trans (mul_le_mul (norm_mul_le ..) (norm_mul_le ..)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) x

scoped instance : NormedRing (E ⊗[k] F) where
  __ := (inferInstance : Ring (E ⊗[k] F))
  __ := (inferInstance : NormedAddCommGroup (E ⊗[k] F))
  norm_mul_le x := norm_le (x * ·) (mul_add x) (norm_nonneg _) fun _ _ =>
    (norm_mul_tmul ..).trans_eq (mul_comm ..)

scoped instance : NormedAlgebra k (E ⊗[k] F) where
  norm_smul_le := norm_smul_le

scoped instance [NormOneClass E] [NormOneClass F]  [Nontrivial (E ⊗[k] F)] : NormOneClass (E ⊗[k] F) where
  norm_one := by
    refine le_antisymm ?_ (one_le_norm_one _)
    rw [Algebra.TensorProduct.one_def]
    exact (norm_tmul_le ..).trans_eq (by simp)

end Ring

scoped instance [NormedCommRing E] [NormedAlgebra k E] [NormedCommRing F] [NormedAlgebra k F]
    [IsUltrametricDist F] [CompleteSpace k] [FiniteDimensional k E] :
    NormedCommRing (E ⊗[k] F) where
  __ := (inferInstance : NormedRing (E ⊗[k] F))
  mul_comm := mul_comm

end OAI.ArithmeticGeometry.Langlands.NATensor

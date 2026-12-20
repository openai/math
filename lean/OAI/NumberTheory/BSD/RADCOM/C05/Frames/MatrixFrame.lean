module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Mat
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Evaluation
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Projection

/-!
# Random matrix design induced by Gaussian columns
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss
open scoped Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.RADCOM.Frames
public section

variable {r m : ℕ} {E : Type*}

section

variable [AddCommGroup E] [Module ℝ E]
  (f : Half r →ₗ[ℝ] Half r →ₗ[ℝ] E)

@[expose] def design (w : Col r m) : Mat m →ₗ[ℝ] E where
  toFun H := ∑ i, ∑ j, H i j • f (w.1 i) (w.2 j)
  map_add' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum, smul_smul]

theorem design_apply (w : Col r m) (H : Mat m) :
    design f w H = ∑ i, ∑ j, H i j • f (w.1 i) (w.2 j) := rfl

theorem design_row (w : Col r m) (H : Mat m) :
    design f w H = ∑ i, f (w.1 i) (∑ j, H i j • w.2 j) := by
  simp [design_apply]

theorem design_col (w : Col r m) (H : Mat m) :
    design f w H = ∑ j, f (∑ i, H i j • w.1 i) (w.2 j) := by
  rw [design_apply, Finset.sum_comm]
  simp [LinearMap.sum_apply]

theorem design_vec (w : Col r m) (u v : Half m) :
    design f w (Matrix.vecMulVec u v) =
      f (eval w (u,v)).1 (eval w (u,v)).2 := by
  rw [design_apply, eval]
  dsimp only
  rw [map_sum f, LinearMap.sum_apply]
  simp [Matrix.vecMulVec_apply, smul_smul, mul_comm]

theorem design_one (w : Col r m) :
    design f w 1 = ∑ i, f (w.1 i) (w.2 i) := by
  simp [design_apply, Matrix.one_apply, ite_smul]

private theorem design_replace (p : Half m) {H : Mat m}
    (hs : H.IsSymm) (h : H *ᵥ p = 0)
    (w : Col r m) (z : Param r) :
    design f (replaceProj p w.1 z.1, replaceProj p w.2 z.2) H = design f w H := by
  have hr (i) : ∑ j, H i j * p j = 0 := congrFun h i
  have hc (j) : ∑ i, H i j * p i = 0 := by
    simp_rw [hs.apply j]; exact hr j
  trans design f (replaceProj p w.1 z.1, w.2) H
  · rw [design_row, design_row]
    simp only [replaceProj, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul,
      hr, zero_smul, add_zero]
  · rw [design_col, design_col]
    simp only [replaceProj, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul,
      hc, zero_smul, add_zero]

end

variable [NormedAddCommGroup E]

section

variable [NormedSpace ℝ E]
  (f : Half r →ₗ[ℝ] Half r →ₗ[ℝ] E)

@[fun_prop] theorem pleasant_design {X : Type*} [PseudoMetricSpace X] [Zero X]
    {w : X → Col r m} {H : X → Mat m} (hw : Pleasant w) (hH : Pleasant H) :
    Pleasant (fun x ↦ design f (w x) (H x)) := by
  simp only [design_apply]
  apply Pleasant.sum; intro i _; apply Pleasant.sum; intro j _
  apply Pleasant.smul
  · exact (Pleasant.linear (Matrix.entryLinearMap ℝ ℝ i j)).comp hH
  fun_prop

theorem avg_design_eval {p : Half m} {H : Mat m}
    (hp : p ⬝ᵥ p = 1) (hs : H.IsSymm) (h : H *ᵥ p = 0)
    (g : E × Param r → ℝ) (hg : Pleasant g := by fun_prop) :
    avg (gauss (Col r m)) (fun w ↦ g (design f w H, eval w (p,p))) =
      avg (gauss (Col r m)) (fun w ↦ avg (gauss (Param r)) (fun z ↦ g (design f w H, z))) := by
  have hm : MeasurePreserving
      (fun x ↦ (replaceProj p x.1.1 x.2.1, replaceProj p x.1.2 x.2.2))
      (gauss (Col r m × Param r)) (gauss (Col r m)) :=
    ((preserving_replaceProj (E := Half r) hp).prod (preserving_replaceProj (E := Half r) hp)).comp preserving_exchange
  rw [← avg_comp hm _ (by fun_prop)]
  simp only [design_replace f p hs h, eval, mix_replaceProj hp, Prod.mk.eta]
  exact gauss_fubini (by fun_prop)

end

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem iid_linear (g : Fin m → Half r →ₗ[ℝ] E) :
    avg (gauss (Fin m → Half r)) (fun x ↦ ‖∑ i, g i (x i)‖ ^ 2) =
      ∑ i, avg (gauss (Half r)) (fun x ↦ ‖g i x‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, avg_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact gauss_eval i (f := fun x ↦ ⟪g i x,g i x⟫) (by fun_prop)
  · intro j _ h
    rw [gauss_eval_pair h.symm (fun x ↦ ⟪g i x.1,g j x.2⟫) (by fun_prop),
      gauss_fubini (by fun_prop)]
    simp only [avg_pull, avg_id, map_zero, inner_zero_right]

variable (f : Half r →ₗ[ℝ] Half r →ₗ[ℝ] E)

omit [FiniteDimensional ℝ E] in
private theorem row_avg (p : Half m) (x : Half r) :
    avg (gauss (Fin m → Half r)) (fun y ↦ ‖f x (∑ j, p j • y j)‖ ^ 2) =
      (p ⬝ᵥ p) * avg (gauss (Half r)) (fun y ↦ ‖f x y‖ ^ 2) := by
  rw [avg_mix p (f := fun y ↦ ‖f x y‖ ^ 2) (by fun_prop)]
  simp only [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (dot_nonneg p), avg_const_mul]

theorem avg_design_sq (H : Mat m) :
    avg (gauss (Col r m)) (fun w ↦ ‖design f w H‖ ^ 2) =
      ‖H‖ ^ 2 * avg (gauss (Param r)) (fun z ↦ ‖f z.1 z.2‖ ^ 2) := by
  have h (y : Fin m → Half r) :
      avg (gauss (Fin m → Half r)) (fun x ↦ ‖design f (x,y) H‖ ^ 2) =
        ∑ i, avg (gauss (Half r)) (fun x ↦ ‖f x (∑ j, H i j • y j)‖ ^ 2) := by
    simp only [design_row]
    exact iid_linear (fun i ↦ f.flip (∑ j, H i j • y j))
  rw [gauss_fubini_symm (by fun_prop), avg_congr h, avg_sum, mat_norm_sq,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [avg_comm (by fun_prop), avg_congr (row_avg f (H i)), avg_const_mul,
    gauss_fubini (by fun_prop)]
  simp only [dotProduct, sq]

end
end OAI.NumberTheory.BSD.RADCOM.Frames

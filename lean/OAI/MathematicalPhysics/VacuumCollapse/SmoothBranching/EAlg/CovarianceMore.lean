module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI

/-!
## Tensor naturality, linearization and boundaries

Here we derive from `CovarianceAPI` naturality of the Lie derivative
and linearized Einstein-Euler operator, and give versions up to the
boundary of an arbitrary open set of agreement. For applications including
the simultaneous chamber problem (Ha5).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Matrix WJ _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ

theorem ten_pull_cov (A S : Mat 4 4) :
    ten (Sᵀ * A * S) = pullMat S *ᵥ ten A := by
  apply mat_injective
  rw [mat_pullMat, mat_ten, mat_ten, symmMat_apply, symmMat_apply, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_mul,
    transpose_transpose, ← mul_assoc]

section Jets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : X} {f g : X → E} {s : Set X}

theorem j1_closure (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (hx : x ∈ closure (interior s)) (h : EqOn f g s) :
    j1 f x = j1 g x :=
  tendsto_nhds_unique_of_frequently_eq
    (j1_cd (m := 0) hf (by decide)).continuousAt
    (j1_cd (m := 0) hg (by decide)).continuousAt
    ((mem_closure_iff_frequently.mp hx).mono fun _ hy =>
      j1_congr (mem_of_superset (mem_interior_iff_mem_nhds.mp hy) (fun _ hz => h hz)))

theorem j2_closure (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hx : x ∈ closure (interior s)) (h : EqOn f g s) :
    j2 f x = j2 g x :=
  tendsto_nhds_unique_of_frequently_eq
    (j2_cd (m := 0) hf (by decide)).continuousAt
    (j2_cd (m := 0) hg (by decide)).continuousAt
    ((mem_closure_iff_frequently.mp hx).mono fun _ hy =>
      j2_congr (mem_of_superset (mem_interior_iff_mem_nhds.mp hy) (fun _ hz => h hz)))

end Jets

variable {φ : X → X} {x : X} {g g' t t' : X → G} {v v' : X → X}
variable {s : Set X}

theorem pullMat_jac_cd {n : ℕ∞ω}
    (hφ : ContDiffAt ℝ (n+1) φ x) (hg : ContDiffAt ℝ n g (φ x)) :
    ContDiffAt ℝ n (fun y => pullMat (jacmat φ y) *ᵥ g (φ y)) x :=
  (pullMat_cd (hφ.jacmat le_rfl)).matrix_mulVec (hg.fun_comp x (hφ.of_le le_self_add))

private theorem lie_j1_killing
    (hg : ContDiffAt ℝ 1 g x) (hd : (mat (g x)).det ≠ 0)
    (hv : ContDiffAt ℝ 1 v x) :
    lie (j1 g x) (j1 v x) = (-2 : ℝ) • killing (j1 g x) (j1 (fun y => mat (g y) *ᵥ v y) x) :=
  lie_killing_j1 (hg.differentiableAt one_ne_zero) hd (hv.differentiableAt one_ne_zero)

theorem lie_pullMat [CovarianceAPI]
    (hφ : ContDiffAt ℝ 2 φ x) (hj : (jacmat φ x).det ≠ 0)
    (hg : ContDiffAt ℝ 1 g (φ x)) (hd : (mat (g (φ x))).det ≠ 0)
    (hv : ContDiffAt ℝ 1 v (φ x)) :
    lie (j1 (fun y => pullMat (jacmat φ y) *ᵥ g (φ y)) x)
        (j1 (fun y => (jacmat φ y)⁻¹ *ᵥ v (φ y)) x) =
      pullMat (jacmat φ x) *ᵥ lie (j1 g (φ x)) (j1 v (φ x)) := by
  have hc := (mat.contDiff.contDiffAt.fun_comp _ hg).matrix_mulVec hv
  have hjc : ContDiffAt ℝ 1 (jacmat φ) x := hφ.jacmat le_rfl
  have hb := (hjc.matrix_inv hj).matrix_mulVec (hv.fun_comp x (hφ.of_le (by decide)))
  rw [lie_j1_killing (pullMat_jac_cd hφ hg) (det_ne_mat_pullMat hj hd) hb,
    lie_j1_killing hg hd hv, mulVec_smul, ← killing_pullMat hφ hj hg hd hc]
  refine congrArg (fun z => (-2 : ℝ) • killing _ z) (j1_congr ?_)
  filter_upwards [hjc.matrix_det.continuousAt.eventually_ne hj] with y hy
  rw [mat_pullMat, ← mulVec_mulVec, mv_inv hy, ← mulVec_mulVec]

section One
variable [CovarianceAPI]
  (hφ : ContDiffAt ℝ 2 φ x) (hj : (jacmat φ x).det ≠ 0)
  (hg : ContDiffAt ℝ 1 g (φ x)) (hg' : ContDiffAt ℝ 1 g' x)
  (hd : (mat (g (φ x))).det ≠ 0)
  (hx : x ∈ closure (interior s))
  (he : EqOn g' (fun y => pullMat (jacmat φ y) *ᵥ g (φ y)) s)

include hφ hj hg hg' hd hx he

theorem lie_overlap
    (hv : ContDiffAt ℝ 1 v (φ x)) (hv' : ContDiffAt ℝ 1 v' x)
    (h : EqOn v' (fun y => (jacmat φ y)⁻¹ *ᵥ v (φ y)) s) :
    lie (j1 g' x) (j1 v' x) =
      pullMat (jacmat φ x) *ᵥ lie (j1 g (φ x)) (j1 v (φ x)) := by
  have hjc : ContDiffAt ℝ 1 (jacmat φ) x := hφ.jacmat le_rfl
  have hb := (hjc.matrix_inv hj).matrix_mulVec (hv.fun_comp x (hφ.of_le (by decide)))
  rw [j1_closure hg' (pullMat_jac_cd hφ hg) hx he,
    j1_closure hv' hb hx h, lie_pullMat hφ hj hg hd hv]

theorem dvg_overlap
    (ht : ContDiffAt ℝ 1 t (φ x)) (ht' : ContDiffAt ℝ 1 t' x)
    (h : EqOn t' (fun y => weigh (jacmat φ y) *ᵥ t (φ y)) s) :
    dvg (j1 g' x) (j1 t' x) =
      |(jacmat φ x).det| • ((jacmat φ x)⁻¹ *ᵥ dvg (j1 g (φ x)) (j1 t (φ x))) := by
  have hjc : ContDiffAt ℝ 1 (jacmat φ) x := hφ.jacmat le_rfl
  have hb := (weigh_cd hjc hj).matrix_mulVec (ht.fun_comp x (hφ.of_le (by decide)))
  rw [j1_closure hg' (pullMat_jac_cd hφ hg) hx he,
    j1_closure ht' hb hx h, dvg_pullMat hφ hj hg hd ht]

end One

theorem ein_line (Λ : ℝ)
    (hg : ContDiffAt ℝ 2 g x) (hd : (mat (g x)).det ≠ 0)
    (ht : ContDiffAt ℝ 2 t x) :
    HasDerivAt (fun r : ℝ => ein Λ (j2 (g + r • t) x))
      (fderiv ℝ (ein Λ) (j2 g x) (j2 t x)) 0 := by
  have he : ContDiffAt ℝ 1 (ein Λ) (j2 g x) :=
    ein_cd contDiffAt_const contDiffAt_id hd
  have hj := (Varies.line (j2 g x) (j2 t x)).congr (f' := fun r => j2 (g + r • t) x)
    (.of_forall fun r => (j2_line hg ht r).symm)
  exact (hj.map (he.differentiableAt one_ne_zero)).deriv

section Two
variable [CovarianceAPI]
  (hφ : ContDiffAt ℝ 3 φ x) (hj : (jacmat φ x).det ≠ 0)
  (hg : ContDiffAt ℝ 2 g (φ x)) (hg' : ContDiffAt ℝ 2 g' x)
  (hd : (mat (g (φ x))).det ≠ 0)
  (hx : x ∈ closure (interior s))
  (he : EqOn g' (fun y => pullMat (jacmat φ y) *ᵥ g (φ y)) s)

include hφ hj hg hg' hd hx he

theorem ein_overlap (Λ : ℝ) :
    ein Λ (j2 g' x) = weigh (jacmat φ x) *ᵥ ein Λ (j2 g (φ x)) := by
  rw [j2_closure hg' (pullMat_jac_cd hφ hg) hx he, ein_pullMat hφ hj hg hd]

theorem ein_lin_overlap
    (ht : ContDiffAt ℝ 2 t (φ x)) (ht' : ContDiffAt ℝ 2 t' x)
    (h : EqOn t' (fun y => pullMat (jacmat φ y) *ᵥ t (φ y)) s)
    (Λ : ℝ) :
    fderiv ℝ (ein Λ) (j2 g' x) (j2 t' x) =
      weigh (jacmat φ x) *ᵥ fderiv ℝ (ein Λ) (j2 g (φ x)) (j2 t (φ x)) := by
  have hx' : g' x = pullMat (jacmat φ x) *ᵥ g (φ x) :=
    congrArg (·.1.1) (j2_closure hg' (pullMat_jac_cd hφ hg) hx he)
  have hd' : (mat (g' x)).det ≠ 0 := by
    rw [hx']; exact det_ne_mat_pullMat hj hd
  let L := (weigh (jacmat φ x)).mulVecLin.toContinuousLinearMap
  apply (ein_line Λ hg' hd' ht').unique
  refine (L.hasFDerivAt.comp_hasDerivAt _ (ein_line Λ hg hd ht)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_det_ne (Varies.line (g (φ x)) (t (φ x))).tendsto hd] with r hr
  change ein Λ (j2 (g' + r • t') x) = weigh (jacmat φ x) *ᵥ ein Λ (j2 (g + r • t) (φ x))
  refine ein_overlap (g := g + r • t) hφ hj ?_ ?_ hr hx ?_ Λ
  · exact hg.add (ht.const_smul r)
  · exact hg'.add (ht'.const_smul r)
  · intro y hy
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [he hy, h hy, mulVec_add, mulVec_smul]

end Two

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg

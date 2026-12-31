module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Matrix calculus

Real matrices, elementwise norm, as used in the coordinate calculations.

* Smoothness of the linear, bilinear and determinant operations and
  of inversion where det ≠ 0
* Partial derivative rules
* Jacobian matrix `jacmat`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter Topology _root_.Set
open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise

sb_fix_matrix

variable {ι m n p E : Type*} [DecidableEq ι] [Fintype ι]
  [Fintype m] [Fintype n] [Fintype p] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {x : E} {s : Set E}

/-! ### Entries -/

def entryL (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)

theorem entryL_apply (i : m) (j : n) (A : Matrix m n ℝ) : entryL i j A = A i j := rfl

section

variable {A : E → Matrix m n ℝ}

theorem contDiffWithinAt_matrix :
    ContDiffWithinAt ℝ k A s x ↔ ∀ i j, ContDiffWithinAt ℝ k (fun y => A y i j) s x :=
  (contDiffWithinAt_pi (Φ := fun y i j => A y i j)).trans
    (forall_congr' fun _ => contDiffWithinAt_pi)

theorem Extensions.ContDiffWithinAt.matrix_elem (h : ContDiffWithinAt ℝ k A s x)
    (i : m) (j : n) : ContDiffWithinAt ℝ k (fun y => A y i j) s x :=
  contDiffWithinAt_matrix.mp h i j

theorem contDiffAt_matrix :
    ContDiffAt ℝ k A x ↔ ∀ i j, ContDiffAt ℝ k (fun y => A y i j) x :=
  (contDiffAt_pi (Φ := fun y i j => A y i j)).trans
    (forall_congr' fun _ => contDiffAt_pi)

theorem Extensions.ContDiffAt.matrix_elem (h : ContDiffAt ℝ k A x)
    (i : m) (j : n) : ContDiffAt ℝ k (fun y => A y i j) x :=
  contDiffAt_matrix.mp h i j

theorem contDiffOn_matrix :
    ContDiffOn ℝ k A s ↔ ∀ i j, ContDiffOn ℝ k (fun y => A y i j) s :=
  (contDiffOn_pi (Φ := fun y i j => A y i j)).trans
    (forall_congr' fun _ => contDiffOn_pi)

theorem Extensions.ContDiffOn.matrix_elem (h : ContDiffOn ℝ k A s)
    (i : m) (j : n) : ContDiffOn ℝ k (fun y => A y i j) s :=
  contDiffOn_matrix.mp h i j

theorem contDiff_matrix :
    ContDiff ℝ k A ↔ ∀ i j, ContDiff ℝ k (fun y => A y i j) :=
  (contDiff_pi (Φ := fun y i j => A y i j)).trans
    (forall_congr' fun _ => contDiff_pi)

theorem Extensions.ContDiff.matrix_elem (h : ContDiff ℝ k A)
    (i : m) (j : n) : ContDiff ℝ k (fun y => A y i j) :=
  contDiff_matrix.mp h i j

omit [Fintype m]

theorem differentiableWithinAt_matrix :
    DifferentiableWithinAt ℝ A s x ↔ ∀ i j, DifferentiableWithinAt ℝ (fun y => A y i j) s x :=
  (differentiableWithinAt_pi (Φ := fun y i j => A y i j)).trans
    (forall_congr' fun _ => differentiableWithinAt_pi)

theorem Extensions.DifferentiableWithinAt.matrix_elem (h : DifferentiableWithinAt ℝ A s x)
    (i : m) (j : n) : DifferentiableWithinAt ℝ (fun y => A y i j) s x :=
  differentiableWithinAt_matrix.mp h i j

theorem differentiableAt_matrix :
    DifferentiableAt ℝ A x ↔ ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x :=
  (differentiableAt_pi (Φ := fun y i j => A y i j)).trans
    (forall_congr' fun _ => differentiableAt_pi)

theorem Extensions.DifferentiableAt.matrix_elem (h : DifferentiableAt ℝ A x)
    (i : m) (j : n) : DifferentiableAt ℝ (fun y => A y i j) x :=
  differentiableAt_matrix.mp h i j

end

variable {t : Set (ι → ℝ)} {z : ι → ℝ} {d : ι}

section

variable {A : (ι → ℝ) → Matrix m n ℝ}

theorem pd_matrix_elem (h : DifferentiableAt ℝ A z) (i : m) (j : n) :
    pd d (fun y => A y i j) z = pd d A z i j :=
  pd_clm_comp (entryL i j) h

theorem pdWithin_matrix_elem (ht : UniqueDiffWithinAt ℝ t z)
    (h : DifferentiableWithinAt ℝ A t z) (i : m) (j : n) :
    pdWithin t d (fun y => A y i j) z = pdWithin t d A z i j :=
  pdWithin_clm_comp ht (entryL i j) h

variable {a : m → n → (ι → ℝ) → ℝ}

theorem pd_matrixOf (h : ∀ i j, DifferentiableAt ℝ (a i j) z) :
    pd d (fun y => Matrix.of fun i j => a i j y) z = Matrix.of fun i j => pd d (a i j) z := by
  ext i j
  exact (pd_matrix_elem (differentiableAt_matrix.mpr h) i j).symm

theorem pdWithin_matrixOf (ht : UniqueDiffWithinAt ℝ t z)
    (h : ∀ i j, DifferentiableWithinAt ℝ (a i j) t z) :
    pdWithin t d (fun y => Matrix.of fun i j => a i j y) z =
      Matrix.of fun i j => pdWithin t d (a i j) z := by
  ext i j
  exact (pdWithin_matrix_elem ht (differentiableWithinAt_matrix.mpr h) i j).symm

end

/-! ### Transpose -/

def transposeL : Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap

theorem transposeL_apply (A : Matrix m n ℝ) : transposeL A = Aᵀ := rfl

section

variable {A : E → Matrix m n ℝ}

theorem Extensions.ContDiffWithinAt.matrix_transpose (h : ContDiffWithinAt ℝ k A s x) :
    ContDiffWithinAt ℝ k (fun y => (A y)ᵀ) s x :=
  contDiffWithinAt_matrix.mpr fun i j => h.matrix_elem j i

theorem Extensions.ContDiffAt.matrix_transpose (h : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun y => (A y)ᵀ) x :=
  contDiffAt_matrix.mpr fun i j => h.matrix_elem j i

theorem Extensions.ContDiffOn.matrix_transpose (h : ContDiffOn ℝ k A s) :
    ContDiffOn ℝ k (fun y => (A y)ᵀ) s :=
  contDiffOn_matrix.mpr fun i j => h.matrix_elem j i

theorem Extensions.ContDiff.matrix_transpose (h : ContDiff ℝ k A) :
    ContDiff ℝ k (fun y => (A y)ᵀ) :=
  contDiff_matrix.mpr fun i j => h.matrix_elem j i

theorem Extensions.DifferentiableWithinAt.matrix_transpose (h : DifferentiableWithinAt ℝ A s x) :
    DifferentiableWithinAt ℝ (fun y => (A y)ᵀ) s x :=
  differentiableWithinAt_matrix.mpr fun i j => h.matrix_elem j i

theorem Extensions.DifferentiableAt.matrix_transpose (h : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => (A y)ᵀ) x :=
  differentiableAt_matrix.mpr fun i j => h.matrix_elem j i

end

theorem pd_matrix_transpose {A : (ι → ℝ) → Matrix m n ℝ} (h : DifferentiableAt ℝ A z) :
    pd d (fun y => (A y)ᵀ) z = (pd d A z)ᵀ :=
  pd_clm_comp transposeL h

theorem pdWithin_matrix_transpose {A : (ι → ℝ) → Matrix m n ℝ}
    (ht : UniqueDiffWithinAt ℝ t z) (h : DifferentiableWithinAt ℝ A t z) :
    pdWithin t d (fun y => (A y)ᵀ) z = (pdWithin t d A z)ᵀ :=
  pdWithin_clm_comp ht transposeL h

theorem fderivWithin_symm {A : E → Matrix n n ℝ} (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s)
    (h : ∀ᶠ y in 𝓝[s] x, (A y).IsSymm) (v : E) :
    (fderivWithin ℝ A s x v).IsSymm := by
  by_cases hA : DifferentiableWithinAt ℝ A s x
  · have he : transposeL ∘ A =ᶠ[𝓝[s] x] A := h
    have hd :=
      (transposeL.hasFDerivAt.comp_hasFDerivWithinAt x hA.hasFDerivWithinAt).fderivWithin hs
    rw [he.fderivWithin_eq (he.eq_of_nhdsWithin hx)] at hd
    exact DFunLike.congr_fun hd.symm v
  · rw [fderivWithin_zero_of_not_differentiableWithinAt hA]
    exact Matrix.isSymm_zero

theorem fderiv_symm {A : E → Matrix n n ℝ} (h : ∀ᶠ y in 𝓝 x, (A y).IsSymm) (v : E) :
    (fderiv ℝ A x v).IsSymm := by
  rw [← fderivWithin_univ]
  exact fderivWithin_symm uniqueDiffWithinAt_univ (mem_univ _)
    (h.filter_mono nhdsWithin_le_nhds) v

theorem pd_symm {A : (ι → ℝ) → Matrix n n ℝ} (h : ∀ᶠ y in 𝓝 z, (A y).IsSymm) (d : ι) :
    (pd d A z).IsSymm :=
  fderiv_symm h _

/-! ### Bilinear operations

Generic helpers first; by passing through the unbundled bilinearity hypothesis,
we avoid repeated defeq problems with nested continuous linear maps.
-/

section

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {B : F → G → H}

theorem isBoundedBilinearMap_of_linear [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (L : F →ₗ[ℝ] G →ₗ[ℝ] H) :
    IsBoundedBilinearMap ℝ (fun q : F × G => L q.1 q.2) :=
  (LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp L)).isBoundedBilinearMap

section

variable {f : E → F} {g : E → G} (hB : IsBoundedBilinearMap ℝ (Function.uncurry B))
include hB

theorem Extensions.IsBoundedBilinearMap.contDiffWithinAt_comp
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x) :
    ContDiffWithinAt ℝ k (fun y => B (f y) (g y)) s x :=
  hB.contDiff.comp_contDiffWithinAt (hf.prodMk hg)

theorem Extensions.IsBoundedBilinearMap.contDiffAt_comp
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => B (f y) (g y)) x :=
  hB.contDiff.comp_contDiffAt x (hf.prodMk hg)

theorem Extensions.IsBoundedBilinearMap.contDiffOn_comp
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) :
    ContDiffOn ℝ k (fun y => B (f y) (g y)) s :=
  hB.contDiff.comp_contDiffOn (hf.prodMk hg)

theorem Extensions.IsBoundedBilinearMap.contDiff_comp
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y => B (f y) (g y)) :=
  hB.contDiff.comp (hf.prodMk hg)

theorem Extensions.IsBoundedBilinearMap.differentiableWithinAt_comp
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    DifferentiableWithinAt ℝ (fun y => B (f y) (g y)) s x :=
  (hB.differentiableAt _).comp_differentiableWithinAt x (hf.prodMk hg)

theorem Extensions.IsBoundedBilinearMap.differentiableAt_comp
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => B (f y) (g y)) x :=
  (hB.differentiableAt _).comp x (hf.prodMk hg)

theorem Extensions.IsBoundedBilinearMap.fderiv_comp_apply
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => B (f y) (g y)) x v =
      B (fderiv ℝ f x v) (g x) + B (f x) (fderiv ℝ g x v) := by
  rw [add_comm]
  exact DFunLike.congr_fun (hB.toContinuousLinearMap.fderiv_of_bilinear hf hg) v

end

variable {f : (ι → ℝ) → F} {g : (ι → ℝ) → G}

theorem Extensions.IsBoundedBilinearMap.pd_comp (hB : IsBoundedBilinearMap ℝ (Function.uncurry B))
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pd d (fun y => B (f y) (g y)) z =
      B (pd d f z) (g z) + B (f z) (pd d g z) :=
  hB.fderiv_comp_apply hf hg _

theorem Extensions.IsBoundedBilinearMap.pdWithin_comp (hB : IsBoundedBilinearMap ℝ (Function.uncurry B))
    (ht : UniqueDiffWithinAt ℝ t z)
    (hf : DifferentiableWithinAt ℝ f t z) (hg : DifferentiableWithinAt ℝ g t z) :
    pdWithin t d (fun y => B (f y) (g y)) z =
      B (pdWithin t d f z) (g z) + B (f z) (pdWithin t d g z) :=
  pdWithin_bilinear ht hB.toContinuousLinearMap hf hg

end

/-! ### Matrix product -/

theorem isBoundedBilinearMap_matrix_mul :
    IsBoundedBilinearMap ℝ
      (Function.uncurry (HMul.hMul : Matrix m n ℝ → Matrix n p ℝ → Matrix m p ℝ)) :=
  isBoundedBilinearMap_of_linear (mulLinearMap (l := m) (m := n) (n := p) (A := ℝ) ℝ)

def matrixMulB : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
  isBoundedBilinearMap_matrix_mul.toContinuousLinearMap

theorem matrixMulB_apply (u : Matrix m n ℝ) (v : Matrix n p ℝ) :
    matrixMulB u v = u * v := rfl

section

variable {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ}

protected theorem Extensions.ContDiffWithinAt.matrix_mul
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x) :
    ContDiffWithinAt ℝ k (fun y => f y * g y) s x :=
  isBoundedBilinearMap_matrix_mul.contDiffWithinAt_comp hf hg

protected theorem Extensions.ContDiffAt.matrix_mul
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => f y * g y) x :=
  isBoundedBilinearMap_matrix_mul.contDiffAt_comp hf hg

protected theorem Extensions.ContDiffOn.matrix_mul
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) :
    ContDiffOn ℝ k (fun y => f y * g y) s :=
  isBoundedBilinearMap_matrix_mul.contDiffOn_comp hf hg

protected theorem Extensions.ContDiff.matrix_mul
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y => f y * g y) :=
  isBoundedBilinearMap_matrix_mul.contDiff_comp hf hg

protected theorem Extensions.DifferentiableWithinAt.matrix_mul
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    DifferentiableWithinAt ℝ (fun y => f y * g y) s x :=
  isBoundedBilinearMap_matrix_mul.differentiableWithinAt_comp hf hg

protected theorem Extensions.DifferentiableAt.matrix_mul
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x :=
  isBoundedBilinearMap_matrix_mul.differentiableAt_comp hf hg

end

section

variable {f : (ι → ℝ) → Matrix m n ℝ} {g : (ι → ℝ) → Matrix n p ℝ}

theorem pd_matrix_mul
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pd d (fun y => f y * g y) z = pd d f z * g z + f z * pd d g z :=
  isBoundedBilinearMap_matrix_mul.pd_comp hf hg

theorem pdWithin_matrix_mul (ht : UniqueDiffWithinAt ℝ t z)
    (hf : DifferentiableWithinAt ℝ f t z) (hg : DifferentiableWithinAt ℝ g t z) :
    pdWithin t d (fun y => f y * g y) z =
      pdWithin t d f z * g z + f z * pdWithin t d g z :=
  isBoundedBilinearMap_matrix_mul.pdWithin_comp ht hf hg

end

/-! ### Matrix-vector product -/

theorem isBoundedBilinearMap_matrix_mulVec :
    IsBoundedBilinearMap ℝ
      (Function.uncurry (Matrix.mulVec : Matrix m n ℝ → _)) :=
  isBoundedBilinearMap_of_linear (Matrix.mulVecBilin (m := m) (n := n) (A := ℝ) ℝ ℝ)

def mulVecB : Matrix m n ℝ →L[ℝ] (n → ℝ) →L[ℝ] (m → ℝ) :=
  isBoundedBilinearMap_matrix_mulVec.toContinuousLinearMap

theorem mulVecB_apply (u : Matrix m n ℝ) (v : n → ℝ) :
    mulVecB u v = u *ᵥ v := rfl

section

variable {f : E → Matrix m n ℝ} {g : E → n → ℝ}

protected theorem Extensions.ContDiffWithinAt.matrix_mulVec
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x) :
    ContDiffWithinAt ℝ k (fun y => f y *ᵥ g y) s x :=
  isBoundedBilinearMap_matrix_mulVec.contDiffWithinAt_comp hf hg

protected theorem Extensions.ContDiffAt.matrix_mulVec
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => f y *ᵥ g y) x :=
  isBoundedBilinearMap_matrix_mulVec.contDiffAt_comp hf hg

protected theorem Extensions.ContDiffOn.matrix_mulVec
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) :
    ContDiffOn ℝ k (fun y => f y *ᵥ g y) s :=
  isBoundedBilinearMap_matrix_mulVec.contDiffOn_comp hf hg

protected theorem Extensions.ContDiff.matrix_mulVec
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y => f y *ᵥ g y) :=
  isBoundedBilinearMap_matrix_mulVec.contDiff_comp hf hg

protected theorem Extensions.DifferentiableWithinAt.matrix_mulVec
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    DifferentiableWithinAt ℝ (fun y => f y *ᵥ g y) s x :=
  isBoundedBilinearMap_matrix_mulVec.differentiableWithinAt_comp hf hg

protected theorem Extensions.DifferentiableAt.matrix_mulVec
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y *ᵥ g y) x :=
  isBoundedBilinearMap_matrix_mulVec.differentiableAt_comp hf hg

end

section

variable {f : (ι → ℝ) → Matrix m n ℝ} {g : (ι → ℝ) → n → ℝ}

theorem pd_matrix_mulVec
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pd d (fun y => f y *ᵥ g y) z = pd d f z *ᵥ g z + f z *ᵥ pd d g z :=
  isBoundedBilinearMap_matrix_mulVec.pd_comp hf hg

theorem pdWithin_matrix_mulVec (ht : UniqueDiffWithinAt ℝ t z)
    (hf : DifferentiableWithinAt ℝ f t z) (hg : DifferentiableWithinAt ℝ g t z) :
    pdWithin t d (fun y => f y *ᵥ g y) z =
      pdWithin t d f z *ᵥ g z + f z *ᵥ pdWithin t d g z :=
  isBoundedBilinearMap_matrix_mulVec.pdWithin_comp ht hf hg

end

/-! ### Dot product -/

theorem isBoundedBilinearMap_dotProduct :
    IsBoundedBilinearMap ℝ (Function.uncurry (dotProduct : (n → ℝ) → _)) :=
  isBoundedBilinearMap_of_linear (dotProductBilin (m := n) (A := ℝ) ℝ ℝ)

def dotProductB : (n → ℝ) →L[ℝ] (n → ℝ) →L[ℝ] ℝ :=
  isBoundedBilinearMap_dotProduct.toContinuousLinearMap

theorem dotProductB_apply (u : n → ℝ) (v : n → ℝ) :
    dotProductB u v = u ⬝ᵥ v := rfl

section

variable {f : E → n → ℝ} {g : E → n → ℝ}

protected theorem Extensions.ContDiffWithinAt.dotProduct
    (hf : ContDiffWithinAt ℝ k f s x) (hg : ContDiffWithinAt ℝ k g s x) :
    ContDiffWithinAt ℝ k (fun y => f y ⬝ᵥ g y) s x :=
  isBoundedBilinearMap_dotProduct.contDiffWithinAt_comp hf hg

protected theorem Extensions.ContDiffAt.dotProduct
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => f y ⬝ᵥ g y) x :=
  isBoundedBilinearMap_dotProduct.contDiffAt_comp hf hg

protected theorem Extensions.ContDiffOn.dotProduct
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s) :
    ContDiffOn ℝ k (fun y => f y ⬝ᵥ g y) s :=
  isBoundedBilinearMap_dotProduct.contDiffOn_comp hf hg

protected theorem Extensions.ContDiff.dotProduct
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y => f y ⬝ᵥ g y) :=
  isBoundedBilinearMap_dotProduct.contDiff_comp hf hg

protected theorem Extensions.DifferentiableWithinAt.dotProduct
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) :
    DifferentiableWithinAt ℝ (fun y => f y ⬝ᵥ g y) s x :=
  isBoundedBilinearMap_dotProduct.differentiableWithinAt_comp hf hg

protected theorem Extensions.DifferentiableAt.dotProduct
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y ⬝ᵥ g y) x :=
  isBoundedBilinearMap_dotProduct.differentiableAt_comp hf hg

end

section

variable {f : (ι → ℝ) → n → ℝ} {g : (ι → ℝ) → n → ℝ}

theorem pd_dotProduct
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pd d (fun y => f y ⬝ᵥ g y) z = pd d f z ⬝ᵥ g z + f z ⬝ᵥ pd d g z :=
  isBoundedBilinearMap_dotProduct.pd_comp hf hg

theorem pdWithin_dotProduct (ht : UniqueDiffWithinAt ℝ t z)
    (hf : DifferentiableWithinAt ℝ f t z) (hg : DifferentiableWithinAt ℝ g t z) :
    pdWithin t d (fun y => f y ⬝ᵥ g y) z =
      pdWithin t d f z ⬝ᵥ g z + f z ⬝ᵥ pdWithin t d g z :=
  isBoundedBilinearMap_dotProduct.pdWithin_comp ht hf hg

end

/-! ### Determinant -/

section Square

variable [DecidableEq n]

/-- The determinant as a continuous multilinear map in the rows. -/
private def detRows : ContinuousMultilinearMap ℝ (fun _ : n => n → ℝ) ℝ :=
  ⟨Matrix.detRowAlternating.toMultilinearMap,
    (continuous_id (X := Matrix n n ℝ)).matrix_det⟩

theorem contDiff_det : ContDiff ℝ k (Matrix.det (n := n) (R := ℝ)) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    ((detRows (n := n)).analyticAt (x := fun i => x i)).contDiffAt

theorem differentiable_det : Differentiable ℝ (Matrix.det (n := n) (R := ℝ)) :=
  (contDiff_det (k := 1)).differentiable (by simp)

section

variable {A : E → Matrix n n ℝ}

theorem Extensions.ContDiffWithinAt.matrix_det (h : ContDiffWithinAt ℝ k A s x) :
    ContDiffWithinAt ℝ k (fun y => (A y).det) s x :=
  contDiff_det.comp_contDiffWithinAt h

theorem Extensions.ContDiffAt.matrix_det (h : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun y => (A y).det) x :=
  contDiff_det.comp_contDiffAt x h

theorem Extensions.ContDiffOn.matrix_det (h : ContDiffOn ℝ k A s) :
    ContDiffOn ℝ k (fun y => (A y).det) s :=
  contDiff_det.comp_contDiffOn h

theorem Extensions.ContDiff.matrix_det (h : ContDiff ℝ k A) :
    ContDiff ℝ k (fun y => (A y).det) :=
  contDiff_det.comp h

theorem Extensions.DifferentiableWithinAt.matrix_det (h : DifferentiableWithinAt ℝ A s x) :
    DifferentiableWithinAt ℝ (fun y => (A y).det) s x :=
  (differentiable_det _).comp_differentiableWithinAt x h

theorem Extensions.DifferentiableAt.matrix_det (h : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => (A y).det) x :=
  (differentiable_det _).comp x h

end

theorem fderiv_det_apply (A B : Matrix n n ℝ) :
    fderiv ℝ Matrix.det A B = (B * A.adjugate).trace := by
  change fderiv ℝ detRows (fun i => A i) (fun i => B i) = _
  rw [((detRows (n := n)).hasFDerivAt _).fderiv, ContinuousMultilinearMap.linearDeriv_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (A.updateRow i (B i)).det = _
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  exact dotProduct_comm _ _

theorem fderiv_det_apply_of_ne_zero {A : Matrix n n ℝ} (h : A.det ≠ 0) (B : Matrix n n ℝ) :
    fderiv ℝ Matrix.det A B = A.det * (A⁻¹ * B).trace := by
  have hadj : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ h, one_smul]
  rw [fderiv_det_apply, Matrix.trace_mul_comm, hadj, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]

theorem pd_det {A : (ι → ℝ) → Matrix n n ℝ} (h : DifferentiableAt ℝ A z)
    (hA : (A z).det ≠ 0) :
    pd d (fun y => (A y).det) z = (A z).det * ((A z)⁻¹ * pd d A z).trace := by
  rw [pd_fun_comp (differentiable_det _) h, fderiv_det_apply_of_ne_zero hA]

theorem pdWithin_det {A : (ι → ℝ) → Matrix n n ℝ} (ht : UniqueDiffWithinAt ℝ t z)
    (h : DifferentiableWithinAt ℝ A t z) (hA : (A z).det ≠ 0) :
    pdWithin t d (fun y => (A y).det) z =
      (A z).det * ((A z)⁻¹ * pdWithin t d A z).trace :=
  (pdWithin_comp_of_differentiableAt ht (differentiable_det _) h).trans
    (fderiv_det_apply_of_ne_zero hA _)

/-! ### Inverse -/

theorem contDiff_adjugate : ContDiff ℝ k (Matrix.adjugate (n := n) (α := ℝ)) := by
  refine contDiff_matrix.mpr fun i j => ?_
  simp only [Matrix.adjugate_apply]
  apply ContDiff.matrix_det
  refine contDiff_matrix.mpr fun a b => ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : a = j
  · simp only [ite_eq_left h]
    exact contDiff_const
  · simp only [ite_eq_right h]
    exact contDiff_id.matrix_elem a b

theorem contDiffAt_matrix_inv {A : Matrix n n ℝ} (h : A.det ≠ 0) :
    ContDiffAt ℝ k (fun B => B⁻¹) A := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (contDiff_det.contDiffAt.inv h).smul contDiff_adjugate.contDiffAt

theorem differentiableAt_matrix_inv {A : Matrix n n ℝ} (h : A.det ≠ 0) :
    DifferentiableAt ℝ (fun B => B⁻¹) A :=
  (contDiffAt_matrix_inv (k := 1) h).differentiableAt (by simp)

section

variable {A : E → Matrix n n ℝ}

theorem Extensions.ContDiffWithinAt.matrix_inv (h : ContDiffWithinAt ℝ k A s x)
    (hA : (A x).det ≠ 0) :
    ContDiffWithinAt ℝ k (fun y => (A y)⁻¹) s x :=
  (contDiffAt_matrix_inv hA).comp_contDiffWithinAt x h

theorem Extensions.ContDiffAt.matrix_inv (h : ContDiffAt ℝ k A x)
    (hA : (A x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => (A y)⁻¹) x :=
  (contDiffAt_matrix_inv hA).comp x h

theorem Extensions.ContDiffOn.matrix_inv (h : ContDiffOn ℝ k A s)
    (hA : ∀ x ∈ s, (A x).det ≠ 0) :
    ContDiffOn ℝ k (fun y => (A y)⁻¹) s :=
  fun _ hx => (h _ hx).matrix_inv (hA _ hx)

theorem Extensions.ContDiff.matrix_inv (h : ContDiff ℝ k A)
    (hA : ∀ x, (A x).det ≠ 0) :
    ContDiff ℝ k (fun y => (A y)⁻¹) :=
  contDiff_iff_contDiffAt.mpr fun _ => h.contDiffAt.matrix_inv (hA _)

theorem Extensions.DifferentiableWithinAt.matrix_inv (h : DifferentiableWithinAt ℝ A s x)
    (hA : (A x).det ≠ 0) :
    DifferentiableWithinAt ℝ (fun y => (A y)⁻¹) s x :=
  (differentiableAt_matrix_inv hA).comp_differentiableWithinAt x h

theorem Extensions.DifferentiableAt.matrix_inv (h : DifferentiableAt ℝ A x)
    (hA : (A x).det ≠ 0) :
    DifferentiableAt ℝ (fun y => (A y)⁻¹) x :=
  (differentiableAt_matrix_inv hA).comp x h

end

theorem fderiv_matrix_inv {A : Matrix n n ℝ} (h : A.det ≠ 0) (B : Matrix n n ℝ) :
    fderiv ℝ (fun C => C⁻¹) A B = -(A⁻¹ * B * A⁻¹) := by
  have he : (fun C => C⁻¹ * C) =ᶠ[𝓝 A] Function.const _ 1 :=
    ((differentiable_det A).continuousAt.eventually_ne h).mono fun C hC =>
      Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC)
  let D := fderiv ℝ (fun C => C⁻¹) A B
  have hD : D * A + A⁻¹ * B = 0 := calc
    _ = fderiv ℝ (fun C => C⁻¹ * C) A B := by
      have hd := isBoundedBilinearMap_matrix_mul.fderiv_comp_apply
        (differentiableAt_matrix_inv h) differentiableAt_id B
      rw [fderiv_id] at hd
      exact hd.symm
    _ = 0 := by rw [he.fderiv_eq, fderiv_const]; rfl
  calc
    D = D * A * A⁻¹ := by
      rw [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), mul_one]
    _ = _ := by rw [eq_neg_of_add_eq_zero_left hD, neg_mul]

theorem pd_matrix_inv {A : (ι → ℝ) → Matrix n n ℝ} (h : DifferentiableAt ℝ A z)
    (hA : (A z).det ≠ 0) :
    pd d (fun y => (A y)⁻¹) z = -((A z)⁻¹ * pd d A z * (A z)⁻¹) :=
  (pd_comp (differentiableAt_matrix_inv hA) h).trans (fderiv_matrix_inv hA _)

theorem pdWithin_matrix_inv {A : (ι → ℝ) → Matrix n n ℝ} (ht : UniqueDiffWithinAt ℝ t z)
    (h : DifferentiableWithinAt ℝ A t z) (hA : (A z).det ≠ 0) :
    pdWithin t d (fun y => (A y)⁻¹) z = -((A z)⁻¹ * pdWithin t d A z * (A z)⁻¹) :=
  (pdWithin_comp_of_differentiableAt ht (differentiableAt_matrix_inv hA) h).trans
    (fderiv_matrix_inv hA _)

end Square

/-! ### Jacobian -/

section

variable {f g : (ι → ℝ) → n → ℝ}

section

omit [Fintype ι]

protected theorem Extensions.Filter.EventuallyEq.jacmat_eq (h : f =ᶠ[𝓝 z] g) :
    jacmat f z = jacmat g z := by
  ext i j
  rw [jacmat_apply, jacmat_apply, h.pd_eq]

protected theorem Extensions.Filter.EventuallyEq.jacmatWithin_eq (h : f =ᶠ[𝓝[t] z] g) (hz : f z = g z) :
    jacmatWithin t f z = jacmatWithin t g z := by
  ext i j
  rw [jacmatWithin_apply, jacmatWithin_apply, h.pdWithin_eq hz]

theorem jacmatWithin_of_mem_nhds (ht : t ∈ 𝓝 z) :
    jacmatWithin t f z = jacmat f z := by
  ext i j
  rw [jacmatWithin_apply, pdWithin_of_mem_nhds ht, jacmat_apply]

theorem jacmatWithin_eq_jacmat (ht : UniqueDiffWithinAt ℝ t z) (hf : DifferentiableAt ℝ f z) :
    jacmatWithin t f z = jacmat f z := by
  ext i j
  rw [jacmatWithin_apply, pdWithin_eq_pd ht hf, jacmat_apply]

theorem jacmat_id : jacmat id z = 1 := by
  ext i j
  rw [jacmat_apply, pd_id, Pi.single_apply, Matrix.one_apply]

end

theorem jacmatWithin_id (ht : UniqueDiffWithinAt ℝ t z) :
    jacmatWithin t id z = 1 := by
  rw [jacmatWithin_eq_jacmat ht differentiableAt_id, jacmat_id]

theorem jacmatWithin_mulVec (t : Set (ι → ℝ)) (f : (ι → ℝ) → n → ℝ) (z v : ι → ℝ) :
    jacmatWithin t f z *ᵥ v = fderivWithin ℝ f t z v := by
  rw [fderivWithin_apply_eq_sum_pdWithin]
  funext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm (pdWithin t j f z i) (v j)

theorem jacmat_mulVec (f : (ι → ℝ) → n → ℝ) (z v : ι → ℝ) :
    jacmat f z *ᵥ v = fderiv ℝ f z v := by
  rw [← jacmatWithin_univ, jacmatWithin_mulVec, fderivWithin_univ]

theorem jacmatWithin_comp [DecidableEq n] {g : (n → ℝ) → p → ℝ} {u : Set (n → ℝ)}
    (ht : UniqueDiffWithinAt ℝ t z) (hg : DifferentiableWithinAt ℝ g u (f z))
    (hf : DifferentiableWithinAt ℝ f t z) (hm : MapsTo f t u) :
    jacmatWithin t (g ∘ f) z = jacmatWithin u g (f z) * jacmatWithin t f z := by
  ext i j
  rw [jacmatWithin_apply, pdWithin_comp ht hg hf hm, ← jacmatWithin_mulVec]
  rfl

theorem jacmat_comp [DecidableEq n] {g : (n → ℝ) → p → ℝ}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    jacmat (g ∘ f) z = jacmat g (f z) * jacmat f z := by
  ext i j
  rw [jacmat_apply, pd_comp hg hf, ← jacmat_mulVec]
  rfl

variable {r : ℕ∞ω}

protected theorem Extensions.ContDiffWithinAt.jacmatWithin (h : ContDiffWithinAt ℝ k f t z)
    (ht : UniqueDiffOn ℝ t) (hz : z ∈ t) (hr : r + 1 ≤ k) :
    ContDiffWithinAt ℝ r (jacmatWithin t f) t z :=
  contDiffWithinAt_matrix.mpr fun i j =>
    contDiffWithinAt_pi.mp (h.pdWithin ht hz j hr) i

protected theorem Extensions.ContDiffAt.jacmat (h : ContDiffAt ℝ k f z) (hr : r + 1 ≤ k) :
    ContDiffAt ℝ r (jacmat f) z :=
  contDiffAt_matrix.mpr fun i j => contDiffAt_pi.mp (h.pd j hr) i

end

section

variable {a b : ℕ} (f : V a → V b) (s : Set (V a))

theorem jacmat_eq_jac : jacmat f = jac (flat a) (flat b) f := rfl

theorem jacmatWithin_eq_jacWithin :
    jacmatWithin s f = jacWithin (flat a) (flat b) f s := rfl

theorem matCL_jacmat (x : V a) :
    matCL b a (jacmat f x) = fderiv ℝ f x :=
  (matCL b a).apply_symm_apply _

theorem matCL_jacmatWithin (x : V a) :
    matCL b a (jacmatWithin s f x) = fderivWithin ℝ f s x :=
  (matCL b a).apply_symm_apply _

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Matrix and metric calculus

Smoothness, derivative and continuity rules for operations on
bilinear forms and related linear algebra.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set _root_.Matrix
open scoped Topology

open scoped Matrix.Norms.Elementwise _root_.ContDiff

sb_fix_matrix

variable {k : ℕ∞ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s : Set E} {x : E} {I : Set ℝ} {t : ℝ}

section Bilinear

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {B : F → G → H}

lemma Extensions.IsBoundedBilinearMap.fderivWithin_comp_apply {f : E → F} {g : E → G}
    (hB : IsBoundedBilinearMap ℝ (Function.uncurry B)) (hs : UniqueDiffWithinAt ℝ s x)
    (hf : DifferentiableWithinAt ℝ f s x) (hg : DifferentiableWithinAt ℝ g s x) (v : E) :
    fderivWithin ℝ (fun x => B (f x) (g x)) s x v =
      B (fderivWithin ℝ f s x v) (g x) + B (f x) (fderivWithin ℝ g s x v) := by
  rw [add_comm]
  exact DFunLike.congr_fun (hB.toContinuousLinearMap.fderivWithin_of_bilinear hf hg hs) v

variable {f : ℝ → F} {g : ℝ → G} {f' : F} {g' : G}

lemma Extensions.IsBoundedBilinearMap.hasDerivWithinAt_comp
    (hB : IsBoundedBilinearMap ℝ (Function.uncurry B))
    (hf : HasDerivWithinAt f f' I t) (hg : HasDerivWithinAt g g' I t) :
    HasDerivWithinAt (fun t => B (f t) (g t)) (B f' (g t) + B (f t) g') I t := by
  rw [add_comm]
  exact (hB.hasFDerivAt _).comp_hasDerivWithinAt t (hf.prodMk hg)

lemma Extensions.IsBoundedBilinearMap.hasDerivAt_comp
    (hB : IsBoundedBilinearMap ℝ (Function.uncurry B))
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => B (f t) (g t)) (B f' (g t) + B (f t) g') t := by
  rw [add_comm]
  exact (hB.hasFDerivAt _).comp_hasDerivAt t (hf.prodMk hg)

end Bilinear

section Matrix

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
variable {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ}
variable {B : ℝ → Matrix n p ℝ} {B' : Matrix n p ℝ}
variable {v w : ℝ → n → ℝ} {v' w' : n → ℝ}

protected lemma Extensions.HasDerivWithinAt.matrix_mul
    (hA : HasDerivWithinAt A A' I t) (hB : HasDerivWithinAt B B' I t) :
    HasDerivWithinAt (fun t => A t * B t) (A' * B t + A t * B') I t :=
  isBoundedBilinearMap_matrix_mul.hasDerivWithinAt_comp hA hB

protected lemma Extensions.HasDerivAt.matrix_mul
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun t => A t * B t) (A' * B t + A t * B') t :=
  isBoundedBilinearMap_matrix_mul.hasDerivAt_comp hA hB

protected lemma Extensions.HasDerivWithinAt.matrix_mulVec
    (hA : HasDerivWithinAt A A' I t) (hv : HasDerivWithinAt v v' I t) :
    HasDerivWithinAt (fun t => A t *ᵥ v t) (A' *ᵥ v t + A t *ᵥ v') I t :=
  isBoundedBilinearMap_matrix_mulVec.hasDerivWithinAt_comp hA hv

protected lemma Extensions.HasDerivAt.matrix_mulVec
    (hA : HasDerivAt A A' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun t => A t *ᵥ v t) (A' *ᵥ v t + A t *ᵥ v') t :=
  isBoundedBilinearMap_matrix_mulVec.hasDerivAt_comp hA hv

protected lemma Extensions.HasDerivWithinAt.dotProduct
    (hv : HasDerivWithinAt v v' I t) (hw : HasDerivWithinAt w w' I t) :
    HasDerivWithinAt (fun t => v t ⬝ᵥ w t) (v' ⬝ᵥ w t + v t ⬝ᵥ w') I t :=
  isBoundedBilinearMap_dotProduct.hasDerivWithinAt_comp hv hw

protected lemma Extensions.HasDerivAt.dotProduct
    (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t => v t ⬝ᵥ w t) (v' ⬝ᵥ w t + v t ⬝ᵥ w') t :=
  isBoundedBilinearMap_dotProduct.hasDerivAt_comp hv hw

variable {C : ℝ → Matrix n n ℝ} {C' : Matrix n n ℝ}

protected lemma Extensions.HasDerivWithinAt.matrix_elem
    (h : HasDerivWithinAt A A' I t) (i : m) (j : n) :
    HasDerivWithinAt (fun t => A t i j) (A' i j) I t :=
  (entryL i j).hasFDerivAt.comp_hasDerivWithinAt t h

protected lemma Extensions.HasDerivWithinAt.matrix_transpose (h : HasDerivWithinAt A A' I t) :
    HasDerivWithinAt (fun t => (A t)ᵀ) A'ᵀ I t :=
  (transposeL (m := m) (n := n)).hasFDerivAt.comp_hasDerivWithinAt t h

protected lemma Extensions.HasDerivWithinAt.matrix_inv [DecidableEq n]
    (h : HasDerivWithinAt C C' I t) (hd : (C t).det ≠ 0) :
    HasDerivWithinAt (fun t => (C t)⁻¹) (-((C t)⁻¹ * C' * (C t)⁻¹)) I t := by
  rw [← fderiv_matrix_inv hd]
  exact (differentiableAt_matrix_inv hd).hasFDerivAt.comp_hasDerivWithinAt t h

protected lemma Extensions.HasDerivAt.matrix_elem (h : HasDerivAt A A' t) (i : m) (j : n) :
    HasDerivAt (fun t => A t i j) (A' i j) t :=
  (entryL i j).hasFDerivAt.comp_hasDerivAt t h

protected lemma Extensions.HasDerivAt.matrix_transpose (h : HasDerivAt A A' t) :
    HasDerivAt (fun t => (A t)ᵀ) A'ᵀ t :=
  (transposeL (m := m) (n := n)).hasFDerivAt.comp_hasDerivAt t h

protected lemma Extensions.HasDerivAt.matrix_inv [DecidableEq n]
    (h : HasDerivAt C C' t) (hd : (C t).det ≠ 0) :
    HasDerivAt (fun t => (C t)⁻¹) (-((C t)⁻¹ * C' * (C t)⁻¹)) t := by
  rw [← fderiv_matrix_inv hd]
  exact (differentiableAt_matrix_inv hd).hasFDerivAt.comp_hasDerivAt t h

variable {g : E → Matrix m n ℝ}

protected lemma Extensions.ContDiffWithinAt.matrix_col (h : ContDiffWithinAt ℝ k g s x) (j : n) :
    ContDiffWithinAt ℝ k (fun x => (g x).col j) s x :=
  contDiffWithinAt_pi.mpr fun i => h.matrix_elem i j

protected lemma Extensions.ContDiffAt.matrix_col (h : ContDiffAt ℝ k g x) (j : n) :
    ContDiffAt ℝ k (fun x => (g x).col j) x :=
  contDiffAt_pi.mpr fun i => h.matrix_elem i j

protected lemma Extensions.ContDiffOn.matrix_col (h : ContDiffOn ℝ k g s) (j : n) :
    ContDiffOn ℝ k (fun x => (g x).col j) s :=
  contDiffOn_pi.mpr fun i => h.matrix_elem i j

protected lemma Extensions.ContDiff.matrix_col (h : ContDiff ℝ k g) (j : n) :
    ContDiff ℝ k (fun x => (g x).col j) :=
  contDiff_pi.mpr fun i => h.matrix_elem i j

omit [Fintype m]

protected lemma Extensions.DifferentiableWithinAt.matrix_col
    (h : DifferentiableWithinAt ℝ g s x) (j : n) :
    DifferentiableWithinAt ℝ (fun x => (g x).col j) s x :=
  differentiableWithinAt_pi.mpr fun i => h.matrix_elem i j

protected lemma Extensions.DifferentiableAt.matrix_col (h : DifferentiableAt ℝ g x) (j : n) :
    DifferentiableAt ℝ (fun x => (g x).col j) x :=
  differentiableAt_pi.mpr fun i => h.matrix_elem i j

end Matrix

variable {m n : ℕ}

section Bil

variable {g : E → Mat n n} {v w : E → V n}

protected lemma Extensions.ContDiffWithinAt.bil (hg : ContDiffWithinAt ℝ k g s x)
    (hv : ContDiffWithinAt ℝ k v s x) (hw : ContDiffWithinAt ℝ k w s x) :
    ContDiffWithinAt ℝ k (fun x => bil (g x) (v x) (w x)) s x :=
  hv.dotProduct (hg.matrix_mulVec hw)

protected lemma Extensions.ContDiffAt.bil (hg : ContDiffAt ℝ k g x) (hv : ContDiffAt ℝ k v x)
    (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun x => bil (g x) (v x) (w x)) x :=
  hv.dotProduct (hg.matrix_mulVec hw)

protected lemma Extensions.ContDiffOn.bil (hg : ContDiffOn ℝ k g s) (hv : ContDiffOn ℝ k v s)
    (hw : ContDiffOn ℝ k w s) :
    ContDiffOn ℝ k (fun x => bil (g x) (v x) (w x)) s :=
  fun x hx => (hg x hx).bil (hv x hx) (hw x hx)

protected lemma Extensions.ContDiff.bil (hg : ContDiff ℝ k g) (hv : ContDiff ℝ k v)
    (hw : ContDiff ℝ k w) :
    ContDiff ℝ k (fun x => bil (g x) (v x) (w x)) :=
  contDiff_iff_contDiffAt.mpr fun _ => hg.contDiffAt.bil hv.contDiffAt hw.contDiffAt

protected lemma Extensions.DifferentiableWithinAt.bil (hg : DifferentiableWithinAt ℝ g s x)
    (hv : DifferentiableWithinAt ℝ v s x) (hw : DifferentiableWithinAt ℝ w s x) :
    DifferentiableWithinAt ℝ (fun x => bil (g x) (v x) (w x)) s x :=
  hv.dotProduct (hg.matrix_mulVec hw)

protected lemma Extensions.DifferentiableAt.bil (hg : DifferentiableAt ℝ g x)
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (fun x => bil (g x) (v x) (w x)) x :=
  hv.dotProduct (hg.matrix_mulVec hw)

protected lemma Extensions.DifferentiableOn.bil (hg : DifferentiableOn ℝ g s)
    (hv : DifferentiableOn ℝ v s) (hw : DifferentiableOn ℝ w s) :
    DifferentiableOn ℝ (fun x => bil (g x) (v x) (w x)) s :=
  fun x hx => (hg x hx).bil (hv x hx) (hw x hx)

protected lemma Extensions.Differentiable.bil (hg : Differentiable ℝ g) (hv : Differentiable ℝ v)
    (hw : Differentiable ℝ w) :
    Differentiable ℝ (fun x => bil (g x) (v x) (w x)) :=
  fun x => (hg x).bil (hv x) (hw x)

lemma fderivWithin_bil (hs : UniqueDiffWithinAt ℝ s x)
    (hg : DifferentiableWithinAt ℝ g s x)
    (hv : DifferentiableWithinAt ℝ v s x)
    (hw : DifferentiableWithinAt ℝ w s x) (a : E) :
    fderivWithin ℝ (fun x => bil (g x) (v x) (w x)) s x a =
      bil (fderivWithin ℝ g s x a) (v x) (w x) +
      bil (g x) (fderivWithin ℝ v s x a) (w x) +
      bil (g x) (v x) (fderivWithin ℝ w s x a) := by
  unfold bil
  rw [isBoundedBilinearMap_dotProduct.fderivWithin_comp_apply hs hv (hg.matrix_mulVec hw),
      isBoundedBilinearMap_matrix_mulVec.fderivWithin_comp_apply hs hg hw,
      dotProduct_add, add_left_comm, add_assoc]

lemma fderiv_bil (hg : DifferentiableAt ℝ g x)
    (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) (a : E) :
    fderiv ℝ (fun x => bil (g x) (v x) (w x)) x a =
      bil (fderiv ℝ g x a) (v x) (w x) +
      bil (g x) (fderiv ℝ v x a) (w x) +
      bil (g x) (v x) (fderiv ℝ w x a) := by
  simp only [← fderivWithin_univ]
  exact fderivWithin_bil uniqueDiffWithinAt_univ hg.differentiableWithinAt
    hv.differentiableWithinAt hw.differentiableWithinAt a

section Partial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set (ι → ℝ)} {x : ι → ℝ} {i : ι}
  {g : (ι → ℝ) → Mat n n} {v w : (ι → ℝ) → V n}

lemma pdWithin_bil (hs : UniqueDiffWithinAt ℝ s x)
    (hg : DifferentiableWithinAt ℝ g s x)
    (hv : DifferentiableWithinAt ℝ v s x)
    (hw : DifferentiableWithinAt ℝ w s x) :
    pdWithin s i (fun x => bil (g x) (v x) (w x)) x =
      bil (pdWithin s i g x) (v x) (w x) +
      bil (g x) (pdWithin s i v x) (w x) +
      bil (g x) (v x) (pdWithin s i w x) :=
  fderivWithin_bil hs hg hv hw _

lemma pd_bil (hg : DifferentiableAt ℝ g x)
    (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) :
    pd i (fun x => bil (g x) (v x) (w x)) x =
      bil (pd i g x) (v x) (w x) +
      bil (g x) (pd i v x) (w x) +
      bil (g x) (v x) (pd i w x) :=
  fderiv_bil hg hv hw _

end Partial

variable {g : ℝ → Mat n n} {g' : Mat n n} {v w : ℝ → V n} {v' w' : V n}

protected lemma Extensions.HasDerivWithinAt.bil (hg : HasDerivWithinAt g g' I t)
    (hv : HasDerivWithinAt v v' I t) (hw : HasDerivWithinAt w w' I t) :
    HasDerivWithinAt (fun t => bil (g t) (v t) (w t))
      (bil g' (v t) (w t) + bil (g t) v' (w t) + bil (g t) (v t) w') I t := by
  unfold SmoothBranching.bil
  refine (hv.dotProduct (hg.matrix_mulVec hw)).congr_deriv ?_
  rw [dotProduct_add, add_left_comm, add_assoc]

protected lemma Extensions.HasDerivAt.bil (hg : HasDerivAt g g' t)
    (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t => bil (g t) (v t) (w t))
      (bil g' (v t) (w t) + bil (g t) v' (w t) + bil (g t) (v t) w') t := by
  unfold SmoothBranching.bil
  refine (hv.dotProduct (hg.matrix_mulVec hw)).congr_deriv ?_
  rw [dotProduct_add, add_left_comm, add_assoc]

end Bil

section Projection

variable {g : E → Mat n n} {A : E → Mat n m}

protected lemma Extensions.ContDiffWithinAt.pull (hg : ContDiffWithinAt ℝ k g s x)
    (hA : ContDiffWithinAt ℝ k A s x) :
    ContDiffWithinAt ℝ k (fun x => pull (g x) (A x)) s x :=
  (hA.matrix_transpose.matrix_mul hg).matrix_mul hA

protected lemma Extensions.ContDiffAt.pull (hg : ContDiffAt ℝ k g x) (hA : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun x => pull (g x) (A x)) x :=
  (hA.matrix_transpose.matrix_mul hg).matrix_mul hA

protected lemma Extensions.ContDiffOn.pull (hg : ContDiffOn ℝ k g s) (hA : ContDiffOn ℝ k A s) :
    ContDiffOn ℝ k (fun x => pull (g x) (A x)) s :=
  fun x hx => (hg x hx).pull (hA x hx)

protected lemma Extensions.ContDiff.pull (hg : ContDiff ℝ k g) (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (fun x => pull (g x) (A x)) :=
  contDiff_iff_contDiffAt.mpr fun _ => hg.contDiffAt.pull hA.contDiffAt

protected lemma Extensions.DifferentiableWithinAt.pull (hg : DifferentiableWithinAt ℝ g s x)
    (hA : DifferentiableWithinAt ℝ A s x) :
    DifferentiableWithinAt ℝ (fun x => pull (g x) (A x)) s x :=
  (hA.matrix_transpose.matrix_mul hg).matrix_mul hA

protected lemma Extensions.DifferentiableAt.pull (hg : DifferentiableAt ℝ g x)
    (hA : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun x => pull (g x) (A x)) x :=
  (hA.matrix_transpose.matrix_mul hg).matrix_mul hA

protected lemma Extensions.DifferentiableOn.pull (hg : DifferentiableOn ℝ g s)
    (hA : DifferentiableOn ℝ A s) :
    DifferentiableOn ℝ (fun x => pull (g x) (A x)) s :=
  fun x hx => (hg x hx).pull (hA x hx)

protected lemma Extensions.Differentiable.pull (hg : Differentiable ℝ g) (hA : Differentiable ℝ A) :
    Differentiable ℝ (fun x => pull (g x) (A x)) :=
  fun x => (hg x).pull (hA x)

protected lemma Extensions.ContDiffWithinAt.proj (hg : ContDiffWithinAt ℝ k g s x)
    (hA : ContDiffWithinAt ℝ k A s x) (hd : (pull (g x) (A x)).det ≠ 0) :
    ContDiffWithinAt ℝ k (fun x => proj (g x) (A x)) s x :=
  (((hg.pull hA).matrix_inv hd).matrix_mul hA.matrix_transpose).matrix_mul hg

protected lemma Extensions.ContDiffAt.proj (hg : ContDiffAt ℝ k g x) (hA : ContDiffAt ℝ k A x)
    (hd : (pull (g x) (A x)).det ≠ 0) :
    ContDiffAt ℝ k (fun x => proj (g x) (A x)) x :=
  (((hg.pull hA).matrix_inv hd).matrix_mul hA.matrix_transpose).matrix_mul hg

protected lemma Extensions.ContDiffOn.proj (hg : ContDiffOn ℝ k g s) (hA : ContDiffOn ℝ k A s)
    (hd : ∀ x ∈ s, (pull (g x) (A x)).det ≠ 0) :
    ContDiffOn ℝ k (fun x => proj (g x) (A x)) s :=
  fun x hx => (hg x hx).proj (hA x hx) (hd x hx)

protected lemma Extensions.ContDiffWithinAt.projPerp (hg : ContDiffWithinAt ℝ k g s x)
    (hA : ContDiffWithinAt ℝ k A s x) (hd : (pull (g x) (A x)).det ≠ 0) :
    ContDiffWithinAt ℝ k (fun x => projPerp (g x) (A x)) s x :=
  contDiffWithinAt_const.sub (hA.matrix_mul (hg.proj hA hd))

protected lemma Extensions.ContDiffAt.projPerp (hg : ContDiffAt ℝ k g x) (hA : ContDiffAt ℝ k A x)
    (hd : (pull (g x) (A x)).det ≠ 0) :
    ContDiffAt ℝ k (fun x => projPerp (g x) (A x)) x :=
  contDiffAt_const.sub (hA.matrix_mul (hg.proj hA hd))

protected lemma Extensions.ContDiffOn.projPerp (hg : ContDiffOn ℝ k g s) (hA : ContDiffOn ℝ k A s)
    (hd : ∀ x ∈ s, (pull (g x) (A x)).det ≠ 0) :
    ContDiffOn ℝ k (fun x => projPerp (g x) (A x)) s :=
  fun x hx => (hg x hx).projPerp (hA x hx) (hd x hx)

variable {X : Type*} {l : Filter X} {g : X → Mat n n} {A : X → Mat n m}
  {g₀ : Mat n n} {A₀ : Mat n m}

protected lemma Extensions.Filter.Tendsto.proj (hg : Tendsto g l (𝓝 g₀))
    (hA : Tendsto A l (𝓝 A₀)) (hd : (pull g₀ A₀).det ≠ 0) :
    Tendsto (fun x => proj (g x) (A x)) l (𝓝 (proj g₀ A₀)) :=
  (((hg.pull hA).matrix_inv hd).matrix_mul hA.matrix_transpose).matrix_mul hg

protected lemma Extensions.Filter.Tendsto.projPerp (hg : Tendsto g l (𝓝 g₀))
    (hA : Tendsto A l (𝓝 A₀)) (hd : (pull g₀ A₀).det ≠ 0) :
    Tendsto (fun x => projPerp (g x) (A x)) l (𝓝 (projPerp g₀ A₀)) :=
  tendsto_const_nhds.sub (hA.matrix_mul (hg.proj hA hd))

end Projection

section Vector

variable {g : E → Mat n n} {v w : E → V n}

protected lemma Extensions.ContDiffWithinAt.bilOrth (hg : ContDiffWithinAt ℝ k g s x)
    (hv : ContDiffWithinAt ℝ k v s x) (hw : ContDiffWithinAt ℝ k w s x)
    (hd : bil (g x) (v x) (v x) ≠ 0) :
    ContDiffWithinAt ℝ k (fun x => bilOrth (g x) (v x) (w x)) s x :=
  hw.sub (((hg.bil hv hw).div (hg.bil hv hv) hd).smul hv)

protected lemma Extensions.ContDiffAt.bilOrth (hg : ContDiffAt ℝ k g x) (hv : ContDiffAt ℝ k v x)
    (hw : ContDiffAt ℝ k w x) (hd : bil (g x) (v x) (v x) ≠ 0) :
    ContDiffAt ℝ k (fun x => bilOrth (g x) (v x) (w x)) x :=
  hw.sub (((hg.bil hv hw).div (hg.bil hv hv) hd).smul hv)

protected lemma Extensions.ContDiffOn.bilOrth (hg : ContDiffOn ℝ k g s) (hv : ContDiffOn ℝ k v s)
    (hw : ContDiffOn ℝ k w s) (hd : ∀ x ∈ s, bil (g x) (v x) (v x) ≠ 0) :
    ContDiffOn ℝ k (fun x => bilOrth (g x) (v x) (w x)) s :=
  fun x hx => (hg x hx).bilOrth (hv x hx) (hw x hx) (hd x hx)

protected lemma Extensions.ContDiffWithinAt.timeUnit (hg : ContDiffWithinAt ℝ k g s x)
    (hv : ContDiffWithinAt ℝ k v s x) (hd : bil (g x) (v x) (v x) < 0) :
    ContDiffWithinAt ℝ k (fun x => timeUnit (g x) (v x)) s x :=
  (((hg.bil hv hv).neg.sqrt (neg_pos.mpr hd).ne').inv
    (Real.sqrt_pos.mpr (neg_pos.mpr hd)).ne').smul hv

protected lemma Extensions.ContDiffAt.timeUnit (hg : ContDiffAt ℝ k g x) (hv : ContDiffAt ℝ k v x)
    (hd : bil (g x) (v x) (v x) < 0) :
    ContDiffAt ℝ k (fun x => timeUnit (g x) (v x)) x :=
  (((hg.bil hv hv).neg.sqrt (neg_pos.mpr hd).ne').inv
    (Real.sqrt_pos.mpr (neg_pos.mpr hd)).ne').smul hv

protected lemma Extensions.ContDiffOn.timeUnit (hg : ContDiffOn ℝ k g s) (hv : ContDiffOn ℝ k v s)
    (hd : ∀ x ∈ s, bil (g x) (v x) (v x) < 0) :
    ContDiffOn ℝ k (fun x => timeUnit (g x) (v x)) s :=
  fun x hx => (hg x hx).timeUnit (hv x hx) (hd x hx)

protected lemma Extensions.Filter.Tendsto.timeUnit {X : Type*} {l : Filter X}
    {g : X → Mat n n} {v : X → V n} {g₀ : Mat n n} {v₀ : V n}
    (hg : Tendsto g l (𝓝 g₀)) (hv : Tendsto v l (𝓝 v₀))
    (hd : bil g₀ v₀ v₀ < 0) :
    Tendsto (fun x => timeUnit (g x) (v x)) l (𝓝 (timeUnit g₀ v₀)) :=
  ((hg.bil hv hv).neg.sqrt.inv₀ (Real.sqrt_pos.mpr (neg_pos.mpr hd)).ne').smul hv

variable {A : E → Mat n m}

protected lemma Extensions.ContDiffWithinAt.prependCol (hv : ContDiffWithinAt ℝ k v s x)
    (hA : ContDiffWithinAt ℝ k A s x) :
    ContDiffWithinAt ℝ k (fun x => prependCol (v x) (A x)) s x :=
  contDiffWithinAt_matrix.mpr fun i =>
    Fin.cases (contDiffWithinAt_pi.mp hv i) fun j => hA.matrix_elem i j

protected lemma Extensions.ContDiffAt.prependCol (hv : ContDiffAt ℝ k v x) (hA : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun x => prependCol (v x) (A x)) x :=
  contDiffAt_matrix.mpr fun i =>
    Fin.cases (contDiffAt_pi.mp hv i) fun j => hA.matrix_elem i j

protected lemma Extensions.ContDiffOn.prependCol (hv : ContDiffOn ℝ k v s) (hA : ContDiffOn ℝ k A s) :
    ContDiffOn ℝ k (fun x => prependCol (v x) (A x)) s :=
  fun x hx => (hv x hx).prependCol (hA x hx)

protected lemma Extensions.ContDiff.prependCol (hv : ContDiff ℝ k v) (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (fun x => prependCol (v x) (A x)) :=
  contDiff_iff_contDiffAt.mpr fun _ => hv.contDiffAt.prependCol hA.contDiffAt

end Vector

section Slice

variable [NeZero n] {g : E → Mat n n}

protected lemma Extensions.ContDiffWithinAt.sliceLapse (hg : ContDiffWithinAt ℝ k g s x)
    (hd : Sliced (g x)) :
    ContDiffWithinAt ℝ k (fun x => sliceLapse (g x)) s x :=
  (((hg.matrix_inv hd.det_ne).matrix_elem 0 0).neg.sqrt (neg_pos.mpr hd.inv_neg).ne').inv
    (Real.sqrt_pos.mpr (neg_pos.mpr hd.inv_neg)).ne'

protected lemma Extensions.ContDiffAt.sliceLapse (hg : ContDiffAt ℝ k g x) (hd : Sliced (g x)) :
    ContDiffAt ℝ k (fun x => sliceLapse (g x)) x :=
  (((hg.matrix_inv hd.det_ne).matrix_elem 0 0).neg.sqrt (neg_pos.mpr hd.inv_neg).ne').inv
    (Real.sqrt_pos.mpr (neg_pos.mpr hd.inv_neg)).ne'

protected lemma Extensions.ContDiffOn.sliceLapse (hg : ContDiffOn ℝ k g s)
    (hd : ∀ x ∈ s, Sliced (g x)) :
    ContDiffOn ℝ k (fun x => sliceLapse (g x)) s :=
  fun x hx => (hg x hx).sliceLapse (hd x hx)

protected lemma Extensions.ContDiffWithinAt.sliceNormal (hg : ContDiffWithinAt ℝ k g s x)
    (hd : Sliced (g x)) :
    ContDiffWithinAt ℝ k (fun x => sliceNormal (g x)) s x :=
  (hg.sliceLapse hd).neg.smul ((hg.matrix_inv hd.det_ne).matrix_col 0)

protected lemma Extensions.ContDiffAt.sliceNormal (hg : ContDiffAt ℝ k g x) (hd : Sliced (g x)) :
    ContDiffAt ℝ k (fun x => sliceNormal (g x)) x :=
  (hg.sliceLapse hd).neg.smul ((hg.matrix_inv hd.det_ne).matrix_col 0)

protected lemma Extensions.ContDiffOn.sliceNormal (hg : ContDiffOn ℝ k g s)
    (hd : ∀ x ∈ s, Sliced (g x)) :
    ContDiffOn ℝ k (fun x => sliceNormal (g x)) s :=
  fun x hx => (hg x hx).sliceNormal (hd x hx)

protected lemma Extensions.ContDiffWithinAt.sliceFlow (hg : ContDiffWithinAt ℝ k g s x)
    (hd : Sliced (g x)) :
    ContDiffWithinAt ℝ k (fun x => sliceFlow (g x)) s x :=
  (((hg.matrix_inv hd.det_ne).matrix_elem 0 0).inv hd.inv_neg.ne).smul
    ((hg.matrix_inv hd.det_ne).matrix_col 0)

protected lemma Extensions.ContDiffAt.sliceFlow (hg : ContDiffAt ℝ k g x) (hd : Sliced (g x)) :
    ContDiffAt ℝ k (fun x => sliceFlow (g x)) x :=
  (((hg.matrix_inv hd.det_ne).matrix_elem 0 0).inv hd.inv_neg.ne).smul
    ((hg.matrix_inv hd.det_ne).matrix_col 0)

protected lemma Extensions.ContDiffOn.sliceFlow (hg : ContDiffOn ℝ k g s) (hd : ∀ x ∈ s, Sliced (g x)) :
    ContDiffOn ℝ k (fun x => sliceFlow (g x)) s :=
  fun x hx => (hg x hx).sliceFlow (hd x hx)

variable {g : E → Mat (m+1) (m+1)}

protected lemma Extensions.ContDiffWithinAt.sliceShift (hg : ContDiffWithinAt ℝ k g s x)
    (hd : Sliced (g x)) :
    ContDiffWithinAt ℝ k (fun x => sliceShift (g x)) s x :=
  (hg.sliceFlow hd).sp.neg

protected lemma Extensions.ContDiffAt.sliceShift (hg : ContDiffAt ℝ k g x) (hd : Sliced (g x)) :
    ContDiffAt ℝ k (fun x => sliceShift (g x)) x :=
  (hg.sliceFlow hd).sp.neg

protected lemma Extensions.ContDiffOn.sliceShift (hg : ContDiffOn ℝ k g s)
    (hd : ∀ x ∈ s, Sliced (g x)) :
    ContDiffOn ℝ k (fun x => sliceShift (g x)) s :=
  fun x hx => (hg x hx).sliceShift (hd x hx)

protected lemma Extensions.ContDiffWithinAt.sliceMetric (hg : ContDiffWithinAt ℝ k g s x) :
    ContDiffWithinAt ℝ k (fun x => sliceMetric (g x)) s x :=
  contDiffWithinAt_matrix.mpr fun i j => hg.matrix_elem i.succ j.succ

protected lemma Extensions.ContDiffAt.sliceMetric (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun x => sliceMetric (g x)) x :=
  contDiffAt_matrix.mpr fun i j => hg.matrix_elem i.succ j.succ

protected lemma Extensions.ContDiffOn.sliceMetric (hg : ContDiffOn ℝ k g s) :
    ContDiffOn ℝ k (fun x => sliceMetric (g x)) s :=
  fun x hx => (hg x hx).sliceMetric

protected lemma Extensions.ContDiff.sliceMetric (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x => sliceMetric (g x)) :=
  contDiff_iff_contDiffAt.mpr fun _ => hg.contDiffAt.sliceMetric

lemma jacmat_tx_eq_sliceIncl (t : ℝ) (x : V m) :
    jacmat (tx t) x = sliceIncl m := by
  refine mat_ext_mulVec fun v => ?_
  rw [jacmat_tx_mulVec, sliceIncl_mulVec]

lemma jacmat_sp_eq_sliceIncl (z : V (m+1)) : jacmat sp z = (sliceIncl m)ᵀ := by
  refine mat_ext_mulVec fun v => ?_
  rw [jacmat_mulVec, sliceIncl_transpose_mulVec]
  exact DFunLike.congr_fun (spCLM m).hasFDerivAt.fderiv v

end Slice

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

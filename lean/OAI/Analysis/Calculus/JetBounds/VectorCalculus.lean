module

public import OAI.Analysis.Calculus.JetBounds.Derivative
public import OAI.Analysis.VectorCalculus.DifferentialOperators
public import OAI.Analysis.VectorCalculus.Adjugate

/-! # Spatial jet estimates for vector calculus operators

First-order cost `pdCost k σ r` corresponds to passing from order k + 1 to
order k at positive radius r.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

namespace JetBounds

def pdCost (k : ℕ) (σ r : ℝ) : ℝ :=
  (k + 1 : ℝ) ^ (max 1 σ) / r

def lapCost (d k : ℕ) (σ r : ℝ) : ℝ :=
  d * pdCost k σ r * pdCost (k + 1) σ r

@[simp] theorem pdCost_unit (k) : pdCost k 1 1 = k + 1 := by simp [pdCost]

theorem pdCost_pos (k) (σ) {r} (hr : 0 < r) : 0 < pdCost k σ r := by
  unfold pdCost
  positivity

open scoped FastVector FastNormed

variable {d m k : ℕ} {σ r A B : ℝ}
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {𝕜 : Type} [RCLike 𝕜]

theorem JetBoundAt.sum_fin {x : E} {f : Fin d → E → F}
    (h : ∀ i, JetBoundAt k σ r (f i) x A) :
    JetBoundAt k σ r (fun y => ∑ i, f i y) x (d * A) := by
  simpa using JetBoundAt.sum (fun i (_ : i ∈ Finset.univ) => h i)

theorem JetBoundAt.d_of_partialDeriv {f : V d → E} {x : V d}
    (h : ∀ i, JetBoundAt k σ r (partialDeriv i f) x A) :
    JetBoundAt k σ r (_root_.fderiv ℝ f) x (d * A) := by
  rw [fderiv_eq_sum_colEmbed]
  exact JetBoundAt.sum_fin fun i => (h i).map_of_le_one _ (norm_colEmbed_le_one i)

/-! ## Components and products -/

section
variable {x : E} {S : Set E} {f g : E → V d 𝕜}

theorem JetBoundAt.coord (i : Fin d) (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => f y i) x A :=
  hf.map_of_le_one _ (coordDivergence_op.restrict.le i)

theorem JetBoundOn.coord (i : Fin d) (hf : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun y => f y i) S A :=
  fun y hy => (hf y hy).coord i

theorem BoundedContDiffOn.coord (i : Fin d) (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => f y i) S :=
  ⟨_, hf.bound.coord i⟩

theorem JetBoundAt.of_coord
    (h : ∀ i, JetBoundAt k σ r (fun y => f y i) x A) : JetBoundAt k σ r f x (d * A) := by
  have hi (i) : JetBoundAt k σ r (fun y => f y i • (unitVec i : V d 𝕜)) x A := by
    simpa using (h i).smul (JetBoundAt.const (unitVec i : V d 𝕜))
  simpa only [sum_unitVec] using JetBoundAt.sum_fin hi

theorem JetBoundAt.dot (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => dot (f y) (g y)) x (A * B) :=
  hf.bilin_one ((dotCLM 𝕜).bilinearRestrictScalars ℝ)
    (by rw [ContinuousLinearMap.norm_bilinearRestrictScalars]; exact norm_dotCLM_le) hg

theorem JetBoundOn.dot (hf : JetBoundOn k σ r f S A) (hg : JetBoundOn k σ r g S B) :
    JetBoundOn k σ r (fun y => dot (f y) (g y)) S (A * B) :=
  fun y hy => (hf y hy).dot (hg y hy)

theorem BoundedContDiffOn.dot (hf : BoundedContDiffOn k f S) (hg : BoundedContDiffOn k g S) :
    BoundedContDiffOn k (fun y => dot (f y) (g y)) S :=
  ⟨_, hf.bound.dot hg.bound⟩

variable {v : E → V m 𝕜}

theorem JetBoundAt.outer (hf : JetBoundAt k σ r f x A) (hv : JetBoundAt k σ r v x B) :
    JetBoundAt k σ r (fun y => outer (f y) (v y)) x (A * B) :=
  hf.bilin_one ((outerCLM 𝕜).bilinearRestrictScalars ℝ)
    (by rw [ContinuousLinearMap.norm_bilinearRestrictScalars]; exact norm_outerCLM_le) hv

theorem JetBoundOn.outer (hf : JetBoundOn k σ r f S A) (hv : JetBoundOn k σ r v S B) :
    JetBoundOn k σ r (fun y => outer (f y) (v y)) S (A * B) :=
  fun y hy => (hf y hy).outer (hv y hy)

theorem BoundedContDiffOn.outer (hf : BoundedContDiffOn k f S) (hv : BoundedContDiffOn k v S) :
    BoundedContDiffOn k (fun y => outer (f y) (v y)) S :=
  ⟨_, hf.bound.outer hv.bound⟩

end

section
variable {x : E} {S : Set E}
variable {f : E → V 3 𝕜} {g : E → V 3 𝕜}

theorem JetBoundAt.of_coord_three
    (h : ∀ i, JetBoundAt k σ r (fun y => f y i) x A) : JetBoundAt k σ r f x (3 * A) := by
  simpa only [Nat.cast_ofNat] using JetBoundAt.of_coord h

theorem JetBoundAt.cross (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => cross (f y) (g y)) x (A * B) :=
  hf.bilin_one ((crossCLM 𝕜).bilinearRestrictScalars ℝ)
    (by rw [ContinuousLinearMap.norm_bilinearRestrictScalars]; exact norm_crossCLM_le) hg

theorem JetBoundOn.cross (hf : JetBoundOn k σ r f S A) (hg : JetBoundOn k σ r g S B) :
    JetBoundOn k σ r (fun y => cross (f y) (g y)) S (A * B) :=
  fun y hy => (hf y hy).cross (hg y hy)

theorem BoundedContDiffOn.cross (hf : BoundedContDiffOn k f S) (hg : BoundedContDiffOn k g S) :
    BoundedContDiffOn k (fun y => cross (f y) (g y)) S :=
  ⟨_, hf.bound.cross hg.bound⟩

end

/-! ## Differential operators -/

section
variable {x : V d} {S : Set (V d)} {f : V d → E}

theorem JetBoundAt.partialDeriv (i : Fin d) (hf : JetBoundAt (k + 1) σ r f x A) (hr : 0 < r) :
    JetBoundAt k σ r (partialDeriv i f) x (pdCost k σ r * A) := by
  simpa only [norm_unitVec, mul_one] using! hf.dir hr (unitVec i)

theorem JetBoundOn.partialDeriv (i : Fin d) (hf : JetBoundOn (k + 1) σ r f S A) (hr : 0 < r) :
    JetBoundOn k σ r (partialDeriv i f) S (pdCost k σ r * A) :=
  fun y hy => (hf y hy).partialDeriv i hr

theorem BoundedContDiffOn.partialDeriv (i : Fin d) (hf : BoundedContDiffOn (k + 1) f S) :
    BoundedContDiffOn k (partialDeriv i f) S :=
  ⟨_, hf.bound.partialDeriv i zero_lt_one⟩

theorem JetBoundAt.coordLaplacian (hf : JetBoundAt (k + 2) σ r f x A) (hr : 0 < r) :
    JetBoundAt k σ r (coordLaplacian f) x (lapCost d k σ r * A) := by
  simp only [lapCost, mul_assoc]
  exact JetBoundAt.sum_fin (fun i => ((hf.partialDeriv (k := k + 1) i hr).partialDeriv i hr))

theorem JetBoundOn.coordLaplacian (hf : JetBoundOn (k + 2) σ r f S A) (hr : 0 < r) :
    JetBoundOn k σ r (coordLaplacian f) S (lapCost d k σ r * A) :=
  fun y hy => (hf y hy).coordLaplacian hr

theorem BoundedContDiffOn.coordLaplacian (hf : BoundedContDiffOn (k + 2) f S) :
    BoundedContDiffOn k (coordLaplacian f) S :=
  ⟨_, hf.bound.coordLaplacian zero_lt_one⟩

section
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
variable {D : (V d → E) → V d → F} {L : Fin d → E →L[𝕜] F}

theorem JetBoundAt.diffOp (h : IsDiffOp D L) (hf : JetBoundAt (k + 1) σ r f x A) (hr : 0 < r) :
    JetBoundAt k σ r (D f) x (d * pdCost k σ r * A) := by
  rw [mul_assoc, h.restrict.eq]
  exact JetBoundAt.sum_fin fun i => (hf.partialDeriv i hr).map_of_le_one _ (h.restrict.le i)

theorem JetBoundOn.diffOp (h : IsDiffOp D L) (hf : JetBoundOn (k + 1) σ r f S A) (hr : 0 < r) :
    JetBoundOn k σ r (D f) S (d * pdCost k σ r * A) :=
  fun y hy => (hf y hy).diffOp h hr

theorem BoundedContDiffOn.diffOp (h : IsDiffOp D L) (hf : BoundedContDiffOn (k + 1) f S) :
    BoundedContDiffOn k (D f) S :=
  ⟨_, hf.bound.diffOp h zero_lt_one⟩

end

variable {u : V d → V d 𝕜} {v : V d → 𝕜}

theorem JetBoundAt.coordDivergence (hu : JetBoundAt (k + 1) σ r u x A) (hr : 0 < r) :
    JetBoundAt k σ r (coordDivergence u) x (d * pdCost k σ r * A) :=
  hu.diffOp coordDivergence_op hr

theorem JetBoundOn.coordDivergence (hu : JetBoundOn (k + 1) σ r u S A) (hr : 0 < r) :
    JetBoundOn k σ r (coordDivergence u) S (d * pdCost k σ r * A) :=
  hu.diffOp coordDivergence_op hr

theorem BoundedContDiffOn.coordDivergence (hu : BoundedContDiffOn (k + 1) u S) :
    BoundedContDiffOn k (coordDivergence u) S :=
  hu.diffOp coordDivergence_op

theorem JetBoundAt.grad (hv : JetBoundAt (k + 1) σ r v x A) (hr : 0 < r) :
    JetBoundAt k σ r (grad v) x (d * pdCost k σ r * A) :=
  hv.diffOp grad_op hr

theorem JetBoundOn.grad (hv : JetBoundOn (k + 1) σ r v S A) (hr : 0 < r) :
    JetBoundOn k σ r (grad v) S (d * pdCost k σ r * A) :=
  hv.diffOp grad_op hr

theorem BoundedContDiffOn.grad (hv : BoundedContDiffOn (k + 1) v S) :
    BoundedContDiffOn k (grad v) S :=
  hv.diffOp grad_op

section
variable {w : V d → V m 𝕜} {M : V d → Mat m d 𝕜}

theorem JetBoundAt.jacobian (hw : JetBoundAt (k + 1) σ r w x A) (hr : 0 < r) :
    JetBoundAt k σ r (jacobian w) x (d * pdCost k σ r * A) :=
  hw.diffOp jacobian_op hr

theorem JetBoundOn.jacobian (hw : JetBoundOn (k + 1) σ r w S A) (hr : 0 < r) :
    JetBoundOn k σ r (jacobian w) S (d * pdCost k σ r * A) :=
  hw.diffOp jacobian_op hr

theorem BoundedContDiffOn.jacobian (hw : BoundedContDiffOn (k + 1) w S) :
    BoundedContDiffOn k (jacobian w) S :=
  hw.diffOp jacobian_op

theorem JetBoundAt.matrixDivergence (hM : JetBoundAt (k + 1) σ r M x A) (hr : 0 < r) :
    JetBoundAt k σ r (matrixDivergence M) x (d * pdCost k σ r * A) :=
  hM.diffOp matrixDivergence_op hr

theorem JetBoundOn.matrixDivergence (hM : JetBoundOn (k + 1) σ r M S A) (hr : 0 < r) :
    JetBoundOn k σ r (matrixDivergence M) S (d * pdCost k σ r * A) :=
  hM.diffOp matrixDivergence_op hr

theorem BoundedContDiffOn.matrixDivergence (hM : BoundedContDiffOn (k + 1) M S) :
    BoundedContDiffOn k (matrixDivergence M) S :=
  hM.diffOp matrixDivergence_op

end

variable [NormedSpace 𝕜 E]

theorem JetBoundAt.advect (hu : JetBoundAt k σ r u x A)
    (hf : JetBoundAt (k + 1) σ r f x B) (hr : 0 < r) :
    JetBoundAt k σ r (advect u f) x (d * pdCost k σ r * A * B) := by
  rw [mul_assoc, mul_assoc, mul_left_comm (pdCost _ _ _) A]
  exact JetBoundAt.sum_fin fun i => (hu.coord i).smul (hf.partialDeriv i hr)

theorem JetBoundOn.advect (hu : JetBoundOn k σ r u S A)
    (hf : JetBoundOn (k + 1) σ r f S B) (hr : 0 < r) :
    JetBoundOn k σ r (advect u f) S (d * pdCost k σ r * A * B) :=
  fun y hy => (hu y hy).advect (hf y hy) hr

theorem BoundedContDiffOn.advect (hu : BoundedContDiffOn k u S) (hf : BoundedContDiffOn (k + 1) f S) :
    BoundedContDiffOn k (advect u f) S :=
  ⟨_, hu.bound.advect hf.bound zero_lt_one⟩

end

section
variable {x : R3} {S : Set R3}
variable {f : R3 → V 3 𝕜}

theorem JetBoundAt.curl (hf : JetBoundAt (k + 1) σ r f x A) (hr : 0 < r) :
    JetBoundAt k σ r (curl f) x (3 * pdCost k σ r * A) := by
  simpa only [Nat.cast_ofNat] using hf.diffOp curl_op hr

theorem JetBoundOn.curl (hf : JetBoundOn (k + 1) σ r f S A) (hr : 0 < r) :
    JetBoundOn k σ r (curl f) S (3 * pdCost k σ r * A) :=
  fun y hy => (hf y hy).curl hr

theorem BoundedContDiffOn.curl (hf : BoundedContDiffOn (k + 1) f S) :
    BoundedContDiffOn k (curl f) S :=
  ⟨_, hf.bound.curl zero_lt_one⟩

end

/-! ## Matrices -/

section
variable {n : ℕ} {x : E} {S : Set E}

namespace JetBoundAt

theorem mat_transp {f : E → Mat m n ℝ} (h : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun x => transp (f x)) x A :=
  h.map_of_le_one _ norm_transpCLM_le

theorem mat_entry {f : E → Mat m n ℝ} (h : JetBoundAt k σ r f x A) (i j) :
    JetBoundAt k σ r (fun x => mentry (f x) i j) x A := by
  simpa [mentry] using (h.clm_apply (.const (unitVec j))).coord i

theorem mat_trace {f : E → Mat n n ℝ} (h : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun x => mtrace (f x)) x (n * A) :=
  sum_fin fun i => h.mat_entry i i

theorem adjug3 {f : E → Mat 3 3 ℝ} (h : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun x => adjug (f x)) x (3 * A ^ 2) := by
  have h2 := h.bilin (adjug₃CLM ℝ) h
  simp only [adjug₃CLM_self, ← sq] at h2
  exact h2.weaken (mul_le_mul_of_nonneg_right norm_adjug₃CLM_le (sq_nonneg _))

theorem det3 {f : E → Mat 3 3 ℝ} (h : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun x => (f x).det) x (A * (3 * A ^ 2)) := by
  simpa [mul_adjug] using (h.mul h.adjug3).mat_entry 0 0

end JetBoundAt

namespace JetBoundOn

theorem mat_transp {f : E → Mat m n ℝ} (h : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun x => transp (f x)) S A :=
  fun x hx => (h x hx).mat_transp

theorem mat_entry {f : E → Mat m n ℝ} (h : JetBoundOn k σ r f S A) (i j) :
    JetBoundOn k σ r (fun x => mentry (f x) i j) S A :=
  fun x hx => (h x hx).mat_entry i j

theorem mat_trace {f : E → Mat n n ℝ} (h : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun x => mtrace (f x)) S (n * A) :=
  fun x hx => (h x hx).mat_trace

theorem adjug3 {f : E → Mat 3 3 ℝ} (h : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun x => adjug (f x)) S (3 * A ^ 2) :=
  fun x hx => (h x hx).adjug3

theorem det3 {f : E → Mat 3 3 ℝ} (h : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun x => (f x).det) S (A * (3 * A ^ 2)) :=
  fun x hx => (h x hx).det3

end JetBoundOn

end

end JetBounds

end

end OAI.Analysis.Calculus

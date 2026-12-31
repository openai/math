module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd

/-!
# Linear and scalar targets; additional chart formulas

Pointwise algebra for maps to line, flat models, and more generally linear
targets.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open Extensions

open Set Filter Topology
open scoped ContDiff

open scoped Matrix

variable {m n : ℕ} {M : Mfd m} {N : Mfd n} {k : ℕ∞ω}
  {f g : M → N} {s : Set M} {x : M} {A B : Mat n m}

/-! ### Further chart formulas -/

lemma IsChart.det_jac_symm_ne {e : OpenPartialHomeomorph M (V m)}
    (he : IsChart M 1 e) {y} (hy : y ∈ e.target) : (jac (flat m) M e.symm y).det ≠ 0 := by
  have hi := he.jac_right_inv (e.map_target hy)
  rw [e.right_inv hy] at hi
  exact Matrix.det_ne_zero_of_left_inverse hi

attribute [local irreducible] HasJacWithinAt

lemma jac_charts {e : OpenPartialHomeomorph M (V m)} {d : OpenPartialHomeomorph N (V n)}
    (he : IsChart M 1 e) (hd : IsChart N 1 d)
    (hf : CdAt M N 1 f x) (hx : x ∈ e.source) (hy : f x ∈ d.source) :
    jac (flat m) (flat n) (d ∘ f ∘ e.symm) (e x) =
      jac N (flat n) d (f x) * jac M N f x * jac (flat m) M e.symm (e x) := by
  rw [← Function.comp_assoc, jac_comp _ _ (he.symm_cdAt (e.map_source hx)),
    e.left_inv hx, jac_comp x (hd.cdAt hy) hf]
  rw [e.left_inv hx]
  exact (hd.cdAt hy).comp x hf

lemma jac_inCharts {a : M} {b : N} (hf : CdAt M N 1 f x)
    (hx : x ∈ (M.chart a).source) (hy : f x ∈ (N.chart b).source) :
    jac (flat m) (flat n) (inCharts M N f a b) (M.chart a x) =
      jac N (flat n) (N.chart b) (f x) * jac M N f x *
        jac (flat m) M (M.chart a).symm (M.chart a x) :=
  jac_charts (M.isChart _) (N.isChart _) hf hx hy

lemma cdWithinAt_iff_forall_chart_symm :
    CdWithinAt M N k f s x ↔ ∀ a : M, x ∈ (M.chart a).source →
      CdWithinAt (flat m) N k (f ∘ (M.chart a).symm)
        ((M.chart a).symm ⁻¹' s) (M.chart a x) := by
  constructor
  · intro h a ha
    refine ⟨?_, fun _ b _ hb => h.2 a b ha ?_⟩
    · have ht := h.1.tendsto.comp ((M.chart a).tendsto_symm_nhdsWithin s ha)
      rwa [ContinuousWithinAt, Function.comp_apply, (M.chart a).left_inv ha]
    · rwa [Function.comp_apply, (M.chart a).left_inv ha] at hb
  · intro h
    refine ⟨?_, fun a b ha hb => (h a ha).2 (M.chart a x) b trivial ?_⟩
    · -- transfer continuity by chart (k=0 level)
      have h0 := (h x (M.mem x)).of_le zero_le
      exact ((cdWithinAt_iff_source ((M.isChart x).of_le zero_le_one)
        (M.mem x)).mpr h0).continuousWithinAt
    · rwa [Function.comp_apply, (M.chart a).left_inv ha]

attribute [local irreducible] CdWithinAt

lemma cdAt_iff_forall_chart_symm :
    CdAt M N k f x ↔ ∀ a : M, x ∈ (M.chart a).source →
      CdAt (flat m) N k (f ∘ (M.chart a).symm) (M.chart a x) :=
  cdWithinAt_iff_forall_chart_symm

lemma hasJacWithinAt_iff_chart_symm :
    HasJacWithinAt M N f A s x ↔
      HasJacWithinAt (flat m) N (f ∘ (M.chart x).symm) A
        ((M.chart x).symm ⁻¹' s) (M.chart x x) := by
  rw [hasJacWithinAt_iff_source (M.isChart _) (M.mem x), jac_chart_symm, Matrix.mul_one]

lemma hasJacAt_iff_chart_symm :
    HasJacAt M N f A x ↔ HasJacAt (flat m) N (f ∘ (M.chart x).symm) A (M.chart x x) :=
  hasJacWithinAt_iff_chart_symm

/-! ### Linear targets -/

section Linear

-- Prefer norm topology on N in statements with continuous linear maps.

attribute [-instance] Mfd.top
attribute [local instance 1] Mfd.top
variable [NormedAddCommGroup N] [NormedSpace ℝ N] [LinearCharts (M := N)]

variable (N)

lemma cdWithinAt_iff_contDiffWithinAt_chart :
    CdWithinAt M N k f s x ↔ ∀ a : M, x ∈ (M.chart a).source →
      ContDiffWithinAt ℝ k (f ∘ (M.chart a).symm) ((M.chart a).symm ⁻¹' s) (M.chart a x) :=
  cdWithinAt_iff_forall_chart_symm.trans
    (forall₂_congr fun _ _ => cdWithinAt_iff_contDiffWithinAt _ _)

lemma cdAt_iff_contDiffAt_chart :
    CdAt M N k f x ↔ ∀ a : M, x ∈ (M.chart a).source →
      ContDiffAt ℝ k (f ∘ (M.chart a).symm) (M.chart a x) :=
  cdAt_iff_forall_chart_symm.trans
    (forall₂_congr fun _ _ => cdAt_iff_contDiffAt _ _)

lemma hasJacWithinAt_iff_hasFDerivWithinAt_chart :
    HasJacWithinAt M N f A s x ↔
      HasFDerivWithinAt (f ∘ (M.chart x).symm) (linCL (flat m) N A)
        ((M.chart x).symm ⁻¹' s) (M.chart x x) :=
  hasJacWithinAt_iff_chart_symm.trans (hasJacWithinAt_iff_hasFDerivWithinAt _ _)

lemma hasJacAt_iff_hasFDerivAt_chart :
    HasJacAt M N f A x ↔
      HasFDerivAt (f ∘ (M.chart x).symm) (linCL (flat m) N A) (M.chart x x) :=
  hasJacAt_iff_chart_symm.trans (hasJacAt_iff_hasFDerivAt _ _)

lemma jac_eq_fderiv_chart : jac M N f x =
    (linCL (flat m) N).symm (fderiv ℝ (f ∘ (M.chart x).symm) (M.chart x x)) := by
  rw [← jac_eq_fderiv, jac, jac, Function.comp_apply, (M.chart x).left_inv (M.mem x)]
  rfl

variable {N}

lemma CdWithinAt.linear_target (h : CdWithinAt M N k f s x)
    (a : M) (ha : x ∈ (M.chart a).source) :
    ContDiffWithinAt ℝ k (f ∘ (M.chart a).symm) ((M.chart a).symm ⁻¹' s) (M.chart a x) :=
  (cdWithinAt_iff_contDiffWithinAt_chart N).mp h a ha

lemma CdAt.linear_target (h : CdAt M N k f x) (a : M) (ha : x ∈ (M.chart a).source) :
    ContDiffAt ℝ k (f ∘ (M.chart a).symm) (M.chart a x) :=
  (cdAt_iff_contDiffAt_chart N).mp h a ha

variable {r : M → ℝ}

lemma CdWithinAt.add (hf : CdWithinAt M N k f s x) (hg : CdWithinAt M N k g s x) :
    CdWithinAt M N k (fun x => f x + g x) s x :=
  (cdWithinAt_iff_contDiffWithinAt_chart N).mpr fun a ha =>
    (hf.linear_target a ha).add (hg.linear_target a ha)

lemma CdAt.add (hf : CdAt M N k f x) (hg : CdAt M N k g x) :
    CdAt M N k (fun x => f x + g x) x :=
  CdWithinAt.add hf hg

lemma CdOn.add (hf : CdOn M N k f s) (hg : CdOn M N k g s) :
    CdOn M N k (fun x => f x + g x) s :=
  fun x hx => (hf x hx).add (hg x hx)

lemma Cd.add (hf : Cd M N k f) (hg : Cd M N k g) :
    Cd M N k (fun x => f x + g x) :=
  fun x => (hf x).add (hg x)

lemma CdWithinAt.neg (hf : CdWithinAt M N k f s x) :
    CdWithinAt M N k (fun x => -f x) s x :=
  (cdWithinAt_iff_contDiffWithinAt_chart N).mpr fun a ha =>
    (hf.linear_target a ha).neg

lemma CdAt.neg (hf : CdAt M N k f x) :
    CdAt M N k (fun x => -f x) x :=
  CdWithinAt.neg hf

lemma CdOn.neg (hf : CdOn M N k f s) :
    CdOn M N k (fun x => -f x) s :=
  fun x hx => (hf x hx).neg

lemma Cd.neg (hf : Cd M N k f) :
    Cd M N k (fun x => -f x) :=
  fun x => (hf x).neg

lemma CdWithinAt.sub (hf : CdWithinAt M N k f s x) (hg : CdWithinAt M N k g s x) :
    CdWithinAt M N k (fun x => f x - g x) s x :=
  (cdWithinAt_iff_contDiffWithinAt_chart N).mpr fun a ha =>
    (hf.linear_target a ha).sub (hg.linear_target a ha)

lemma CdAt.sub (hf : CdAt M N k f x) (hg : CdAt M N k g x) :
    CdAt M N k (fun x => f x - g x) x :=
  CdWithinAt.sub hf hg

lemma CdOn.sub (hf : CdOn M N k f s) (hg : CdOn M N k g s) :
    CdOn M N k (fun x => f x - g x) s :=
  fun x hx => (hf x hx).sub (hg x hx)

lemma Cd.sub (hf : Cd M N k f) (hg : Cd M N k g) :
    Cd M N k (fun x => f x - g x) :=
  fun x => (hf x).sub (hg x)

lemma CdWithinAt.smul (hr : CdWithinAt M line k r s x) (hf : CdWithinAt M N k f s x) :
    CdWithinAt M N k (fun x => r x • f x) s x :=
  (cdWithinAt_iff_contDiffWithinAt_chart N).mpr fun a ha =>
    (hr.linear_target a ha).smul (hf.linear_target a ha)

lemma CdAt.smul (hr : CdAt M line k r x) (hf : CdAt M N k f x) :
    CdAt M N k (fun x => r x • f x) x :=
  CdWithinAt.smul hr hf

lemma CdOn.smul (hr : CdOn M line k r s) (hf : CdOn M N k f s) :
    CdOn M N k (fun x => r x • f x) s :=
  fun x hx => (hr x hx).smul (hf x hx)

lemma Cd.smul (hr : Cd M line k r) (hf : Cd M N k f) :
    Cd M N k (fun x => r x • f x) :=
  fun x => (hr x).smul (hf x)

variable {ι : Type*} {F : ι → M → N} {t : Finset ι}

lemma cdWithinAt_sum (h : ∀ i ∈ t, CdWithinAt M N k (F i) s x) :
    CdWithinAt M N k (fun x => ∑ i ∈ t, F i x) s x :=
  (cdWithinAt_iff_contDiffWithinAt_chart N).mpr fun a ha =>
    ContDiffWithinAt.sum (fun i hi => (h i hi).linear_target a ha)

lemma cdAt_sum (h : ∀ i ∈ t, CdAt M N k (F i) x) :
    CdAt M N k (fun x => ∑ i ∈ t, F i x) x :=
  cdWithinAt_sum h

lemma cdOn_sum (h : ∀ i ∈ t, CdOn M N k (F i) s) :
    CdOn M N k (fun x => ∑ i ∈ t, F i x) s :=
  fun x hx => cdWithinAt_sum (fun i hi => h i hi x hx)

lemma cd_sum (h : ∀ i ∈ t, Cd M N k (F i)) :
    Cd M N k (fun x => ∑ i ∈ t, F i x) :=
  fun x => cdAt_sum (fun i hi => h i hi x)

lemma HasJacWithinAt.linear_target (h : HasJacWithinAt M N f A s x) :
    HasFDerivWithinAt (f ∘ (M.chart x).symm) (linCL (flat m) N A)
      ((M.chart x).symm ⁻¹' s) (M.chart x x) :=
  (hasJacWithinAt_iff_hasFDerivWithinAt_chart N).mp h

lemma HasJacWithinAt.add (hf : HasJacWithinAt M N f A s x)
    (hg : HasJacWithinAt M N g B s x) :
    HasJacWithinAt M N (fun x => f x + g x) (A + B) s x := by
  rw [hasJacWithinAt_iff_hasFDerivWithinAt_chart, map_add]
  exact hf.linear_target.add hg.linear_target

lemma HasJacAt.add (hf : HasJacAt M N f A x)
    (hg : HasJacAt M N g B x) :
    HasJacAt M N (fun x => f x + g x) (A + B) x :=
  HasJacWithinAt.add hf hg

lemma HasJacWithinAt.neg (hf : HasJacWithinAt M N f A s x) :
    HasJacWithinAt M N (fun x => -f x) (-A) s x := by
  rw [hasJacWithinAt_iff_hasFDerivWithinAt_chart, map_neg]
  exact hf.linear_target.neg

lemma HasJacAt.neg (hf : HasJacAt M N f A x) :
    HasJacAt M N (fun x => -f x) (-A) x :=
  HasJacWithinAt.neg hf

lemma HasJacWithinAt.sub (hf : HasJacWithinAt M N f A s x)
    (hg : HasJacWithinAt M N g B s x) :
    HasJacWithinAt M N (fun x => f x - g x) (A - B) s x := by
  rw [hasJacWithinAt_iff_hasFDerivWithinAt_chart, map_sub]
  exact hf.linear_target.sub hg.linear_target

lemma HasJacAt.sub (hf : HasJacAt M N f A x)
    (hg : HasJacAt M N g B x) :
    HasJacAt M N (fun x => f x - g x) (A - B) x :=
  HasJacWithinAt.sub hf hg

lemma HasJacWithinAt.const_smul (hf : HasJacWithinAt M N f A s x) (c : ℝ) :
    HasJacWithinAt M N (fun x => c • f x) (c • A) s x := by
  rw [hasJacWithinAt_iff_hasFDerivWithinAt_chart, map_smul]
  exact hf.linear_target.const_smul c

lemma HasJacAt.const_smul (hf : HasJacAt M N f A x) (c : ℝ) :
    HasJacAt M N (fun x => c • f x) (c • A) x :=
  HasJacWithinAt.const_smul hf c

end Linear

/-! ### Scalar targets -/

section Scalar
variable {r t : M → ℝ}

lemma CdWithinAt.mul (hr : CdWithinAt M line k r s x) (ht : CdWithinAt M line k t s x) :
    CdWithinAt M line k (fun x => r x * t x) s x :=
  (cdWithinAt_iff_contDiffWithinAt_chart line).mpr fun a ha =>
    (hr.linear_target a ha).mul (ht.linear_target a ha)

lemma CdAt.mul (hr : CdAt M line k r x) (ht : CdAt M line k t x) :
    CdAt M line k (fun x => r x * t x) x :=
  CdWithinAt.mul hr ht

lemma CdOn.mul (hr : CdOn M line k r s) (ht : CdOn M line k t s) :
    CdOn M line k (fun x => r x * t x) s :=
  fun x hx => (hr x hx).mul (ht x hx)

lemma Cd.mul (hr : Cd M line k r) (ht : Cd M line k t) :
    Cd M line k (fun x => r x * t x) :=
  fun x => (hr x).mul (ht x)

lemma CdWithinAt.pow (hr : CdWithinAt M line k r s x) (i : ℕ) :
    CdWithinAt M line k (fun x => r x ^ i) s x :=
  (cdWithinAt_iff_contDiffWithinAt_chart line).mpr fun a ha => (hr.linear_target a ha).pow i

lemma CdAt.pow (hr : CdAt M line k r x) (i : ℕ) :
    CdAt M line k (fun x => r x ^ i) x :=
  CdWithinAt.pow hr i

lemma CdOn.pow (hr : CdOn M line k r s) (i : ℕ) :
    CdOn M line k (fun x => r x ^ i) s :=
  fun x hx => (hr x hx).pow i

lemma Cd.pow (hr : Cd M line k r) (i : ℕ) :
    Cd M line k (fun x => r x ^ i) :=
  fun x => (hr x).pow i

lemma CdWithinAt.inv (ht : CdWithinAt M line k t s x) (h : t x ≠ 0) :
    CdWithinAt M line k (fun x => (t x)⁻¹) s x :=
  (cdWithinAt_iff_contDiffWithinAt_chart line).mpr fun a ha =>
    (ht.linear_target a ha).inv (by rwa [Function.comp_apply, (M.chart a).left_inv ha])

lemma CdAt.inv (ht : CdAt M line k t x) (h : t x ≠ 0) :
    CdAt M line k (fun x => (t x)⁻¹) x :=
  CdWithinAt.inv ht h

lemma CdOn.inv (ht : CdOn M line k t s) (h : ∀ x ∈ s, t x ≠ 0) :
    CdOn M line k (fun x => (t x)⁻¹) s :=
  fun x hx => (ht x hx).inv (h x hx)

lemma Cd.inv (ht : Cd M line k t) (h : ∀ x, t x ≠ 0) :
    Cd M line k (fun x => (t x)⁻¹) :=
  fun x => (ht x).inv (h x)

lemma CdWithinAt.div (hr : CdWithinAt M line k r s x) (ht : CdWithinAt M line k t s x)
    (h : t x ≠ 0) :
    CdWithinAt M line k (fun x => r x / t x) s x :=
  (cdWithinAt_iff_contDiffWithinAt_chart line).mpr fun a ha =>
    (hr.linear_target a ha).div (ht.linear_target a ha)
      (by rwa [(M.chart a).left_inv ha])

lemma CdAt.div (hr : CdAt M line k r x) (ht : CdAt M line k t x)
    (h : t x ≠ 0) :
    CdAt M line k (fun x => r x / t x) x :=
  CdWithinAt.div hr ht h

lemma CdOn.div (hr : CdOn M line k r s) (ht : CdOn M line k t s)
    (h : ∀ x ∈ s, t x ≠ 0) :
    CdOn M line k (fun x => r x / t x) s :=
  fun x hx => (hr x hx).div (ht x hx) (h x hx)

lemma Cd.div (hr : Cd M line k r) (ht : Cd M line k t)
    (h : ∀ x, t x ≠ 0) :
    Cd M line k (fun x => r x / t x) :=
  fun x => (hr x).div (ht x) (h x)

variable {R T : Mat 1 m}

lemma HasJacWithinAt.mul (hr : HasJacWithinAt M line r R s x)
    (ht : HasJacWithinAt M line t T s x) :
    HasJacWithinAt M line (fun x => r x * t x) (r x • T + t x • R) s x := by
  rw [hasJacWithinAt_iff_hasFDerivWithinAt_chart, map_add, map_smul, map_smul]
  have h := hr.linear_target.mul ht.linear_target
  rw [Function.comp_apply, Function.comp_apply, (M.chart x).left_inv (M.mem x)] at h
  exact h

lemma HasJacAt.mul (hr : HasJacAt M line r R x) (ht : HasJacAt M line t T x) :
    HasJacAt M line (fun x => r x * t x) (r x • T + t x • R) x :=
  HasJacWithinAt.mul hr ht

end Scalar

section
variable {F : M → V n}

lemma cdWithinAt_pi :
    CdWithinAt M (flat n) k F s x ↔ ∀ i, CdWithinAt M line k (fun x => F x i) s x := by
  simp_rw [cdWithinAt_iff_contDiffWithinAt_chart]
  exact ⟨fun h i a ha => contDiffWithinAt_pi.mp (h a ha) i,
    fun h a ha => contDiffWithinAt_pi.mpr (fun i => h i a ha)⟩

lemma cdAt_pi :
    CdAt M (flat n) k F x ↔ ∀ i, CdAt M line k (fun x => F x i) x :=
  cdWithinAt_pi

lemma cdOn_pi :
    CdOn M (flat n) k F s ↔ ∀ i, CdOn M line k (fun x => F x i) s :=
  ⟨fun h i x hx => cdWithinAt_pi.mp (h x hx) i,
    fun h x hx => cdWithinAt_pi.mpr (fun i => h i x hx)⟩

lemma cd_pi :
    Cd M (flat n) k F ↔ ∀ i, Cd M line k (fun x => F x i) :=
  ⟨fun h i x => cdAt_pi.mp (h x) i,
    fun h x => cdAt_pi.mpr (fun i => h i x)⟩

lemma hasJacWithinAt_pi :
    HasJacWithinAt M (flat n) F A s x ↔
      ∀ i, HasJacWithinAt M line (fun x => F x i) (Matrix.replicateRow _ (A i)) s x := by
  simp_rw [hasJacWithinAt_iff_hasFDerivWithinAt_chart]
  let L := fun i => linCL (flat m) line (Matrix.replicateRow _ (A i))
  have eq : linCL (flat m) (flat n) A = ContinuousLinearMap.pi L := by
    exact ContinuousLinearMap.ext fun v => funext fun i => by
      change linCL (flat m) (flat n) A v i = linCL (flat m) line (Matrix.replicateRow _ (A i)) v
      rw [linCL_apply, linCL_apply]; rfl
  rw [eq]
  exact hasFDerivWithinAt_pi (φ := fun i => (fun x => F x i) ∘ (M.chart x).symm)

lemma hasJacAt_pi :
    HasJacAt M (flat n) F A x ↔
      ∀ i, HasJacAt M line (fun x => F x i) (Matrix.replicateRow _ (A i)) x :=
  hasJacWithinAt_pi

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

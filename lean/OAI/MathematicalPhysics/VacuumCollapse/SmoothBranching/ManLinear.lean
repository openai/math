module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac

/-!
# Linear model manifolds

For flat space, the line, or any product of these:
* `cdAt_iff_contDiffAt`, etc.
* `hasJacAt_iff_hasFDerivAt`, etc.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff

variable {m n : ℕ}

private lemma continuous_of_chart {M : Mfd m} {N : Mfd n}
    {f : M → N} {s : Set M} {x : M}
    (hm : (M.chart x).source = univ) (hn : (N.chart (f x)).source = univ)
    (h : ContinuousWithinAt (inCharts M N f x (f x)) ((M.chart x).symm ⁻¹' s) (M.chart x x)) :
    ContinuousWithinAt f s x := by
  have em y := (M.chart x).left_inv (show y ∈ _ by rw [hm]; trivial)
  have en y := (N.chart (f x)).left_inv (show y ∈ _ by rw [hn]; trivial)
  have hs : MapsTo (M.chart x) s ((M.chart x).symm ⁻¹' s) := by
    intro y hy
    rw [mem_preimage, em]; exact hy
  have h' := h.comp ((M.chart x).continuousAt (M.mem x)).continuousWithinAt hs
  simp only [inCharts, Function.comp_def, em] at h'
  have hc := ((N.chart (f x)).continuousAt_symm ((N.chart (f x)).map_source
    (N.mem (f x)))).comp_continuousWithinAt (f := N.chart (f x) ∘ f) h'
  simpa only [Function.comp_def, en] using hc

section

/- Here we additionally assume normed structures, to state lemmas in terms
of ContDiff, fderiv etc.; don't assume defeq of this norm topology and
the manifold topology. -/

attribute [-instance] Mfd.top

class LinearCharts {M : Mfd m} [NormedAddCommGroup M] [NormedSpace ℝ M] where
  equiv : M ≃L[ℝ] V m
  chart_eq (p : M) : ⇑(M.chart p) = ⇑equiv
  source_eq (p : M) : (M.chart p).source = univ

instance : LinearCharts (M := line) where
  equiv := (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).symm
  chart_eq _ := rfl
  source_eq _ := rfl

instance : LinearCharts (M := flat m) where
  equiv := .refl ℝ _
  chart_eq _ := rfl
  source_eq _ := rfl

variable (M : Mfd m) [NormedAddCommGroup M] [NormedSpace ℝ M] [LinearCharts (M := M)]
variable (N : Mfd n) [NormedAddCommGroup N] [NormedSpace ℝ N] [LinearCharts (M := N)]

abbrev linChart : M ≃L[ℝ] V m := LinearCharts.equiv

lemma linChart_eq (x : M) : ⇑(M.chart x) = ⇑(linChart M) :=
  LinearCharts.chart_eq x

lemma linChart_symm_eq (x : M) :
    ⇑(@OpenPartialHomeomorph.symm _ _ M.top _ (M.chart x)) = ⇑(linChart M).symm := by
  ext y
  obtain ⟨z, rfl⟩ := (linChart M).surjective y
  rw [ContinuousLinearEquiv.symm_apply_apply, ← linChart_eq M x]
  exact @OpenPartialHomeomorph.left_inv _ _ M.top _ (M.chart x) _ (by rw [LinearCharts.source_eq]; trivial)

instance : LinearCharts (M := M ×ᵐ N) where
  equiv := ((linChart M).prodCongr (linChart N)).trans (vprod m n)
  chart_eq x := by
    funext y
    change vprod m n (M.chart x.1 y.1, N.chart x.2 y.2) = _
    rw [linChart_eq, linChart_eq]; rfl
  source_eq x := by
    refine eq_univ_of_forall (fun y => ⟨⟨?_, ?_⟩, trivial⟩)
    · exact show y.1 ∈ (M.chart x.1).source by rw [LinearCharts.source_eq]; trivial
    · exact show y.2 ∈ (N.chart x.2).source by rw [LinearCharts.source_eq]; trivial

variable {k : ℕ∞ω} {f : M → N} {s : Set M} {x : M}

lemma cdWithinAt_iff_contDiffWithinAt :
    CdWithinAt M N k f s x ↔ ContDiffWithinAt ℝ k f s x := by
  rw [← (linChart M).symm.contDiffWithinAt_comp_iff,
    ← (linChart N).comp_contDiffWithinAt_iff]
  unfold CdWithinAt
  constructor
  · intro h
    have H := h.2 _ _ (M.mem _) (N.mem _)
    rw [inCharts, linChart_symm_eq, linChart_eq, linChart_eq] at H
    exact H
  · intro h
    have H : ∀ (p : M) (q : N), ContDiffWithinAt ℝ k (inCharts M N f p q)
        ((@OpenPartialHomeomorph.symm _ _ M.top _ (M.chart p)) ⁻¹' s) (M.chart p x) := by
      intro p q
      rw [inCharts, linChart_symm_eq, linChart_eq, linChart_eq]
      exact h
    exact ⟨continuous_of_chart (LinearCharts.source_eq _) (LinearCharts.source_eq _)
      (H _ _).continuousWithinAt, fun p q _ _ => H p q⟩

lemma cdAt_iff_contDiffAt : CdAt M N k f x ↔ ContDiffAt ℝ k f x :=
  (cdWithinAt_iff_contDiffWithinAt M N).trans contDiffWithinAt_univ

lemma cdOn_iff_contDiffOn : CdOn M N k f s ↔ ContDiffOn ℝ k f s :=
  forall₂_congr fun _ _ => cdWithinAt_iff_contDiffWithinAt M N

lemma cd_iff_contDiff : Cd M N k f ↔ ContDiff ℝ k f :=
  cdOn_univ.symm.trans ((cdOn_iff_contDiffOn M N).trans contDiffOn_univ)

lemma reg_linear : Reg M k := (cd_iff_contDiff M M).mpr contDiff_id

lemma uniqueDiff_preimage_symm_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (s : Set E) (x : E) :
    UniqueDiffWithinAt ℝ (e.symm ⁻¹' s) (e x) ↔ UniqueDiffWithinAt ℝ s x := by
  rw [← e.image_eq_preimage_symm]
  constructor
  · intro h
    have H := e.symm.hasFDerivWithinAt.uniqueDiffWithinAt_of_continuousLinearEquiv e.symm h
    rwa [e.symm_apply_apply, e.symm_image_image] at H
  · exact e.hasFDerivWithinAt.uniqueDiffWithinAt_of_continuousLinearEquiv e

lemma uniqueJacWithinAt_iff : UniqueJacWithinAt M s x ↔ UniqueDiffWithinAt ℝ s x := by
  rw [UniqueJacWithinAt, linChart_symm_eq, linChart_eq, uniqueDiff_preimage_symm_iff]

/-- Like `matCL`, using the linear charts. -/
def linCL : Mat n m ≃L[ℝ] (M →L[ℝ] N) :=
  (matCL n m).trans ((linChart M).symm.arrowCongr (linChart N).symm)

open scoped Matrix

lemma linCL_apply (A : Mat n m) (x : M) :
    linCL M N A x = (linChart N).symm (A *ᵥ linChart M x) := rfl

lemma linCL_symm_mulVec (L : M →L[ℝ] N) (v : V m) :
    (linCL M N).symm L *ᵥ v = linChart N (L ((linChart M).symm v)) := by
  apply (linChart N).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  nth_rw 1 [← (linChart M).apply_symm_apply v]
  rw [← linCL_apply, ContinuousLinearEquiv.apply_symm_apply]

lemma hasJacWithinAt_iff_hasFDerivWithinAt {A : Mat n m} :
    HasJacWithinAt M N f A s x ↔ HasFDerivWithinAt f (linCL M N A) s x := by
  unfold HasJacWithinAt
  rw [and_iff_right_of_imp (fun h => continuous_of_chart (LinearCharts.source_eq _)
    (LinearCharts.source_eq _) h.continuousWithinAt)]
  rw [inCharts, linChart_symm_eq, linChart_eq, linChart_eq,
    ContinuousLinearEquiv.comp_hasFDerivWithinAt_iff',
    ContinuousLinearEquiv.comp_right_hasFDerivWithinAt_iff',
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma hasJacAt_iff_hasFDerivAt {A : Mat n m} :
    HasJacAt M N f A x ↔ HasFDerivAt f (linCL M N A) x :=
  (hasJacWithinAt_iff_hasFDerivWithinAt M N).trans hasFDerivWithinAt_univ

lemma jacWithin_eq_fderivWithin (hs : UniqueDiffWithinAt ℝ s x) :
    jacWithin M N f s x = (linCL M N).symm (fderivWithin ℝ f s x) := by
  have hu := (uniqueDiff_preimage_symm_iff (linChart M) s x).mpr hs
  rw [jacWithin, inCharts, linChart_symm_eq, linChart_eq, linChart_eq,
    ContinuousLinearEquiv.comp_fderivWithin _ hu,
    ContinuousLinearEquiv.comp_right_fderivWithin _ hu,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma jac_eq_fderiv : jac M N f x = (linCL M N).symm (fderiv ℝ f x) := by
  rw [← jacWithin_univ, jacWithin_eq_fderivWithin M N uniqueDiffWithinAt_univ, fderivWithin_univ]

lemma jac_mulVec (v : V m) :
    jac M N f x *ᵥ v = linChart N (fderiv ℝ f x ((linChart M).symm v)) := by
  rw [jac_eq_fderiv, linCL_symm_mulVec]

lemma linChart_flat (x : V m) : linChart (flat m) x = x := rfl

lemma linChart_symm_flat (x : V m) : (linChart (flat m)).symm x = x := rfl

lemma linChart_line (x : ℝ) : linChart line x = fun _ => x := rfl

lemma linChart_symm_line (x : V 1) : (linChart line).symm x = x 0 := rfl

lemma linChart_prod (x : M × N) :
    linChart (M ×ᵐ N) x = vprod m n (linChart M x.1, linChart N x.2) := rfl

lemma linChart_symm_prod (x : V (m + n)) :
    (linChart (M ×ᵐ N)).symm x =
      ((linChart M).symm ((vprod m n).symm x).1,
       (linChart N).symm ((vprod m n).symm x).2) := rfl

lemma reg_line : Reg line k := reg_linear _

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

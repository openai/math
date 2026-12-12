import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
A map between real Banach spaces is a local diffeomorphism at any point where its derivative is
invertible and it is smooth on a neighborhood.
-/

namespace OAI.Geometry.Manifold

open Function Set _root_.Manifold Filter
open scoped _root_.Topology _root_.Manifold ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth local diffeomorphism test on open Euclidean/linear charts. -/
theorem isLocalDiffeomorphAt_of_hasFDerivAt [CompleteSpace E] {s : Set E} {x : E} (hx : s ∈ 𝓝 x)
    {f : E → F} {φ : E ≃L[ℝ] F} (h : ContDiffOn ℝ ∞ f s)
    (hf : HasFDerivAt f (φ : E →L[ℝ] F) x) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  have ha := h.contDiffAt hx
  have hm : fderiv ℝ f ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) ∈ 𝓝 x :=
    (ha.continuousAt_fderiv (by simp)) (hf.fderiv.symm ▸ φ.nhds)
  obtain ⟨u, hu, ho, hb⟩ := mem_nhds_iff.mp (inter_mem hx hm)
  let e := ha.toOpenPartialHomeomorph f hf (by simp)
  let Q := e.restrOpen u ho
  have q : Q.source ⊆ u := by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_right
  have hr : ContDiffOn ℝ ∞ f Q.source := h.mono (q.trans (hu.trans inter_subset_left))
  have he : ContDiffOn ℝ ∞ Q.symm Q.target := by
    intro y hy
    let v := Q.symm y
    have r := Q.map_target hy
    let ⟨w, hw⟩ := (hu (q r)).2
    have ht : ContDiffAt ℝ ∞ f v := hr.contDiffAt (Q.open_source.mem_nhds r)
    refine (Q.contDiffAt_symm hy (show HasFDerivAt Q (w : E →L[ℝ] F) (Q.symm y) from ?_)
        ht).contDiffWithinAt
    rw [hw]
    exact (ht.differentiableAt (by simp)).hasFDerivAt
  let P : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞ := {
    __ := Q
    contMDiffOn_toFun := hr.contMDiffOn
    contMDiffOn_invFun := he.contMDiffOn }
  exact ⟨P, show x ∈ e.source ∩ u from ⟨ha.mem_toOpenPartialHomeomorph_source _ _, hb⟩,
    fun _ _ => rfl⟩

end OAI.Geometry.Manifold

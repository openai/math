module

public import OAI.GeometricTopology.SmoothEmbedding.SupportedMotion

namespace OAI

@[expose] public section

namespace GeometricTopology.SmoothEmbedding
open Set Function Filter Metric Topology TopologicalSpace
open scoped NNReal ContDiff
set_option autoImplicit false
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable (p : OpenPartialHomeomorph E F) (m : SmoothHomeomorph E)
def conjugate (x : F) : F := by classical exact if x ∈ p.target then p (m (p.symm x)) else x
variable {p m}
omit [CompleteSpace E] [NormedSpace ℝ F] [CompleteSpace F] in
theorem conjugate_apply {x} (h : x ∈ p.source) : conjugate p m (p x) = p (m x) := by
 classical rw [conjugate, ite_eq_left (p.map_source h), p.left_inv h]

namespace SmoothHomeomorph
/-- Conjugate in a chart, extend on the nose outside its image. -/
theorem move (d : RegularEmbedding (⇑p) p.source) (s : m.SupportedIn p.source) :
    ∃ q : SmoothHomeomorph F, q.SupportedIn p.target ∧ ∀ x ∈ p.source, q (p x) = p (m x) := by
 let f := conjugate p m; let g := conjugate p m.inverse
 have a (m : SmoothHomeomorph E) (s : m.SupportedIn p.source) : LeftInverse (conjugate p m.inverse) (conjugate p m) := by
   classical intro x; by_cases h : x ∈ p.target
   · rw [← p.right_inv h, conjugate_apply (p.map_target h), conjugate_apply ((s.mem_iff _).mpr (p.map_target h)),
       show m.inverse (m (p.symm x)) = p.symm x from m.homeomorph.symm_apply_apply _]
   simp [conjugate, h]
 have b : Bijective f := ⟨(a m s).injective, RightInverse.surjective (a m.inverse s.inverse)⟩
 have h (x) (w : x ∈ p.target) : RegularAt f x := by
   classical
   have h1 := RegularAt.inverse d.regularAt w
   refine RegularAt.congr_eventuallyEq (RegularAt.comp (RegularAt.comp h1 (m.regularAt _)) (d.regularAt _ ?_)) ?_
   · exact (s.mem_iff _).mpr (p.map_target w)
   filter_upwards [p.open_target.mem_nhds w] with y v; unfold f; rw [conjugate, ite_eq_left v]; rfl
 obtain ⟨K, u, j, w⟩ := s
 have c : ∀ x, x ∉ p '' K → f x = x := by
   classical intro x v; unfold f; rw [conjugate]; split_ifs with k
   · rw [w _ (fun w => v ⟨_, w, p.right_inv k⟩), p.right_inv k]
   rfl
 have y := j.image_of_continuousOn (d.cont.mono u)
 have t x : RegularAt f x := by
   by_cases v : x ∈ p '' K
   · exact h x (image_mono u v |> fun g => by rwa [p.image_source_eq_target] at g)
   apply RegularAt.id.congr_eventuallyEq; filter_upwards [y.isClosed.compl_mem_nhds v] with x k; exact c _ k
 obtain ⟨q, a⟩ := of_gluing f (continuous_iff_continuousAt.mpr fun x => (t x).cont) b t
 exact ⟨q, ⟨_, by rw [← p.image_source_eq_target]; exact image_mono u, y, fun x w => by rw [a, c x w]⟩,
    fun x v => (congrFun a _).trans (SmoothEmbedding.conjugate_apply v)⟩
end SmoothHomeomorph
end
end GeometricTopology.SmoothEmbedding

end

end OAI

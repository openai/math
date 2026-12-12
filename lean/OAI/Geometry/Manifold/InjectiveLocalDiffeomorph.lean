import OAI.Geometry.Skein.CompactIsotopy

/-!
An injective local diffeomorphism on an open set determines a smooth partial equivalence onto its
image.
-/

namespace OAI.Geometry.Manifold.InjectiveLocalDiffeomorph

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

variable {E M T N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace N] [ChartedSpace T N]

def choosePreimage (f : M → N) (U : Set M) [Nonempty M] (n : N) : M :=
  Classical.epsilon fun x => x ∈ U ∧ f x = n
/-- Patch local diffeos. -/
def toSmoothPartialEquiv [Nonempty M] (f : M → N) (U : Set M) (e : IsOpen U) (h : InjOn f U)
    (p : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, T) ∞ f x) : SmoothPartialEquiv E T M N := by
  have w (x : N) (y : x ∈ f '' U) : choosePreimage f U x ∈ U ∧ f (choosePreimage f U x) = x :=
    Classical.epsilon_spec y
  let g := choosePreimage f U
  have l (x : M) (b : x ∈ U) : g (f x) = x :=
    h (w _ (mem_image_of_mem _ b)).1 b (w _ (mem_image_of_mem _ b)).2
  have fnb (x : M) (b : x ∈ U) : Filter.map f (𝓝 x)=𝓝 (f x) := by
    obtain ⟨g, i, r⟩ := p x b
    exact (Filter.map_congr (Eventually.mono (g.open_source.mem_nhds i) fun _ j => r j)).trans
      ((g.toOpenPartialHomeomorph.map_nhds_eq i).trans (congrArg nhds (r i).symm))
  exact {
    toFun := f
    source := U
    target := f '' U
    invFun := g
    map_source' := fun _ y => mem_image_of_mem _ y
    map_target' := fun y a => (w y a).1
    left_inv' := l
    right_inv' := fun y a => (w y a).2
    open_source := e
    open_target := isOpen_iff_mem_nhds.mpr (by
      rintro x ⟨x, b, rfl⟩
      rw [← fnb x b]
      exact eventually_map.mpr (Eventually.mono (e.mem_nhds b) fun z i => mem_image_of_mem _ i))
    contMDiffOn_toFun := fun x hx => (p x hx).contMDiffAt.contMDiffWithinAt
    contMDiffOn_invFun := by
      rintro x ⟨x, b, rfl⟩
      let τ := p x b
      refine (τ.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
      rw [← fnb x b]
      exact eventually_map.mpr (τ.localInverse_eventuallyEq_left.and (e.mem_nhds b) |>.mono (by
        intro y a; exact (l _ a.2).trans a.1.symm)) }

end

end OAI.Geometry.Manifold.InjectiveLocalDiffeomorph

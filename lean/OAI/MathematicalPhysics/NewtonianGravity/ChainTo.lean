module

public import OAI.MathematicalPhysics.NewtonianGravity.Directional
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Convenience chaining for germs

`hf.chainTo hg` proves a property of the function composed in the order
`f`-then-`g`. It also accepts a third argument `f x = y`, for using the
hypothesis about `g` at a named point rather than `f x`. Even when this
argument is reflexivity, this helps avoid premature higher-order
unification with a composed argument having multiple ways to decompose
it, such as `a (b x)` or a pair.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

public section

open scoped ContDiff

namespace Dx

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x v : E} {f : E → F} {df y : F} {g : F → G} {dg : G}

theorem chainTo (h : Dx x v f df) (hg : Dx y df g dg)
    (hy : f x = y := by rfl) : Dx x v (fun z => g (f z)) dg :=
  Dx.comp (hy.symm ▸ hg) h

theorem chainToF (h : Dx x v f df) (hg : DifferentiableAt ℝ g y)
    (hy : f x = y := by rfl) : Dx x v (fun z => g (f z)) (fderiv ℝ g y df) :=
  h.chainTo (Dx.fderiv hg df) hy

/-- Compare two variations of a germ, e.g., the results of two chains. -/
theorem eq_of_sameGerm {f' : E → F} {df' : F} (h : Dx x v f df) (h' : Dx x v f' df')
    (he : Filter.EventuallyEq (nhds x) f f') : df = df' :=
  h.eq.symm.trans (h'.congr_of_eventuallyEq he).eq

end Dx

theorem ContinuousAt.chainTo {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {f : α → β} {g : β → γ} {x : α} {y : β}
    (hf : ContinuousAt f x) (hg : ContinuousAt g y)
    (h : f x = y := by rfl) : ContinuousAt (fun z => g (f z)) x :=
  ContinuousAt.comp (h.symm ▸ hg) hf

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : E → F} {g : F → G} {x : E} {y : F}

theorem DifferentiableAt.chainTo
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g y)
    (h : f x = y := by rfl) : DifferentiableAt 𝕜 (fun z => g (f z)) x :=
  DifferentiableAt.comp x (h.symm ▸ hg) hf

theorem ContDiffAt.chainTo {n : ℕ∞ω}
    (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g y)
    (h : f x = y := by rfl) : ContDiffAt 𝕜 n (fun z => g (f z)) x :=
  ContDiffAt.comp x (h.symm ▸ hg) hf

end

end OAI.MathematicalPhysics.NewtonianGravity

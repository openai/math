module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralDefs
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StrongStarAt.WaveSpectralStrongStar -- internal
import Mathlib.Analysis.InnerProductSpace.Adjoint

-- internal

/-!
# Criterion for strong-star convergence from loss estimates

Suppose a uniformly bounded family of operators converges on each element
of a dense subset. This gives strong convergence. To get strong convergence
also for the transposes, it suffices additionally to have norm convergence
into a weaker Hilbert space (e.g., losing a derivative): functionals from
that space are dense in the dual.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StrongStarAt

set_option autoImplicit false

open Filter
open scoped Topology

variable {𝕜 E F G ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {A : ι → E →L[𝕜] F} {a : E →L[𝕜] F} {l : Filter ι}

-- begin internal

open InnerProductSpace ContinuousLinearMap

private theorem dense_range (J : F →L[𝕜] G) (hJ : Function.Injective J) :
    DenseRange (fun f : G →L[𝕜] 𝕜 => f.comp J) := by
  have h : DenseRange (adjoint J) := by
    change Dense ((adjoint J).range : Set F)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← J.orthogonal_ker,
      LinearMap.ker_eq_bot.mpr hJ]
    simp
  apply ((toDual 𝕜 F).surjective.denseRange.comp h (toDual 𝕜 F).continuous).mono
  rintro _ ⟨y, rfl⟩
  exact ⟨toDual 𝕜 G y, ContinuousLinearMap.ext fun x => (adjoint_inner_left J x y).symm⟩

-- end internal

theorem of_loss (hb : ∃ C : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ C)
    (h : Dense {x | Tendsto (fun i => A i x) l (𝓝 (a x))})
    (J : F →L[𝕜] G) (hJ : Function.Injective J)
    (hd : ∀ ε > 0, ∀ᶠ i in l, ∀ x, ‖J (A i x - a x)‖ ≤ ε * ‖x‖) :
    StrongStarAt A l a := /-impl-/ by
  have ht : Tendsto (fun i => J.comp (A i)) l (𝓝 (J.comp a)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hd _ (half_pos hε)] with i hi
    rw [dist_eq_norm]
    refine (opNorm_le_bound _ (half_pos hε).le ?_).trans_lt (half_lt_self hε)
    intro x
    rw [sub_apply, comp_apply, comp_apply, ← map_sub]
    exact hi x
  refine of_dense hb h ((dense_range J hJ).mono ?_)
  rintro _ ⟨f, rfl⟩
  exact ((compL 𝕜 E G 𝕜 f).continuous.tendsto _).comp ht

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StrongStarAt

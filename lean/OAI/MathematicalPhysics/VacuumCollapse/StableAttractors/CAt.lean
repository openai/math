module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Left-to-right composition of differentiability witnesses

These argument-order variants tend to elaborate smoothly
without restating intermediate points or functions:
`exact hf.thenPost hg`. Aim to infer from evidence rather than expected
type (especially useful when intermediate functions are projections).
We avoid early propagation of expected type at the application; Lean
can still use it, e.g. while finalizing the application with some arguments
still pending (cf. `Lean/Elab/App.lean`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt

set_option autoImplicit false

section

variable {A B C : Type*}

@[elab_without_expected_type]
theorem Extensions.ContinuousAt.thenPost [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A → B} {g : B → C} {x : A}
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun a => g (f a)) x := hg.comp hf

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup C] [NormedSpace 𝕜 C]
  {f : A → B} {g : B → C} {x : A}

@[elab_without_expected_type]
theorem Extensions.ContDiffAt.thenPost {n : WithTop ℕ∞}
    (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g (f x)) :
    ContDiffAt 𝕜 n (fun a => g (f a)) x := hg.comp x hf

open Extensions

@[elab_without_expected_type]
theorem Extensions.ContDiffAt.thenPost_eq {n : WithTop ℕ∞} {y : B}
    (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g y) (e : f x = y) :
    ContDiffAt 𝕜 n (fun a => g (f a)) x := by
  subst y
  exact hf.thenPost hg

@[elab_without_expected_type]
theorem Extensions.DifferentiableAt.thenPost
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g (f x)) :
    DifferentiableAt 𝕜 (fun a => g (f a)) x := hg.comp x hf

@[elab_without_expected_type]
theorem Extensions.DifferentiableAt.thenPost_apply
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g (f x)) (v : A) :
    fderiv 𝕜 (fun a => g (f a)) x v = fderiv 𝕜 g (f x) (fderiv 𝕜 f x v) :=
  DFunLike.congr_fun (fderiv_comp x hg hf) v

@[elab_without_expected_type]
theorem Extensions.HasFDerivAt.thenPost {f' : A →L[𝕜] B} {g' : B →L[𝕜] C}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' (f x)) :
    HasFDerivAt (fun a => g (f a)) (g'.comp f') x := hg.comp x hf

end

open Extensions

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Like `hg.chain hf` but with the order reversed and avoiding early
propagation of expected type. Can help elaboration in large expressions. -/
@[elab_without_expected_type]
theorem thenPost {k : ℕ∞} {x : E} {f : E → F} {g : F → G}
    (hf : CAt k f x) (hg : CAt k g (f x)) :
    CAt k (fun y => g (f y)) x :=
  hg.chain hf

@[elab_without_expected_type]
theorem thenPost_eq {k : ℕ∞} {x : E} {y : F} {f : E → F} {g : F → G}
    (hf : CAt k f x) (hg : CAt k g y) (e : f x = y) :
    CAt k (fun y => g (f y)) x :=
  ContDiffAt.thenPost_eq hf hg e

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt

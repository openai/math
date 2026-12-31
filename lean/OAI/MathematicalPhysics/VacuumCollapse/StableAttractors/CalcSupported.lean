module
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness via support

It suffices to show smoothness at points of closed support
(cf. Mathlib's manifold version `contMDiff_of_tsupport`).
Useful e.g. for cutoff products: just check the other factor
on the closed support of the cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} {f : E → F} {x : E}

theorem contDiffAt_of_tsupport (h : x ∈ tsupport f → ContDiffAt 𝕜 n f x) :
    ContDiffAt 𝕜 n f x := by
  by_cases hx : x ∈ tsupport f
  · exact h hx
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem contDiff_of_tsupport (h : ∀ x ∈ tsupport f, ContDiffAt 𝕜 n f x) :
    ContDiff 𝕜 n f :=
  contDiff_iff_contDiffAt.mpr fun x => contDiffAt_of_tsupport (h x)

variable {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [Module R F]
  [IsBoundedSMul R F] [IsScalarTower 𝕜 R F] {a : E → R}

theorem contDiffAt_smul_of_tsupport (ha : ContDiffAt 𝕜 n a x)
    (hf : x ∈ tsupport a → ContDiffAt 𝕜 n f x) :
    ContDiffAt 𝕜 n (fun y => a y • f y) x :=
  contDiffAt_of_tsupport fun hx => ha.smul (hf (tsupport_smul_subset_left a f hx))

theorem contDiff_smul_of_tsupport (ha : ContDiff 𝕜 n a)
    (hf : ∀ x ∈ tsupport a, ContDiffAt 𝕜 n f x) :
    ContDiff 𝕜 n (fun y => a y • f y) :=
  contDiff_iff_contDiffAt.mpr fun x => contDiffAt_smul_of_tsupport ha.contDiffAt (hf x)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

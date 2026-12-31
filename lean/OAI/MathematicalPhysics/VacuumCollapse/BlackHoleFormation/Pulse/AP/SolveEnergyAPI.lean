module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Box.SolveShape
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSystem

/-!
# Uniqueness by symmetric hyperbolic energy
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Annulus cutoff on the spin bundle. -/
def restrictQ (D : Set Pt) (a b : ℝ) : Set Pt :=
  {p ∈ D | qsq p.u ∈ Icc a b}

/-- Compactness when spinors are bounded above and away from zero. -/
structure RingCompact (D : Set Pt) : Prop where
  nonzero : ∀ p ∈ D, p.u ≠ 0
  compact : ∀ a b, 0 < a → IsCompact (restrictQ D a b)

/-- A local description `φ ≤ 0` ensuring membership. Active
barriers admit a joint strict inward direction and verify a normal test. -/
def Protected (D : Set Pt) (p : Pt) (test : (Pt → ℝ) → Prop) : Prop :=
  ∃ (barriers : List (Pt → ℝ)) (v : Pt),
    (∀ᶠ q in 𝓝 p, (∀ φ ∈ barriers, φ q ≤ 0) → q ∈ D) ∧
    ∀ φ ∈ barriers, DifferentiableAt ℝ φ p ∧ φ p ≤ 0 ∧
      (φ p = 0 → fderiv ℝ φ p v < 0 ∧ test φ)

namespace Operator
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def apply (M : Fin 4 → Pt → E →L[ℝ] E) (u : Pt → E) (p : Pt) : E :=
  ∑ i, M i p (fderiv ℝ u p (leg p i))

/-- Symbol on dφ. -/
def symbol (M : Fin 4 → Pt → E →L[ℝ] E) (p : Pt) (φ : Pt → ℝ) : E →L[ℝ] E :=
  ∑ i, fderiv ℝ φ p (leg p i) • M i p

def graph (M : Fin 4 → Pt → E →L[ℝ] E) (p : Pt) (d : ℝ) : E →L[ℝ] E :=
  M 3 p - d • M 0 p

/-- A linear principal-part system with a strict time direction
on each ring. -/
structure Regular (D : Set Pt) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (M : Fin 4 → Pt → E →L[ℝ] E) : Prop where
  mats : ∀ p ∈ D, ∀ i, ContDiffAt ℝ 1 (M i) p
  sym : ∀ p ∈ D, ∀ i v w, H (M i p v) w = H (M i p w) v
  timely : ∀ a b, 0 < a → ∃ d, ∀ p ∈ restrictQ D a b, ∀ v, v ≠ 0 →
    0 < H (graph M p d v) v

end Operator

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

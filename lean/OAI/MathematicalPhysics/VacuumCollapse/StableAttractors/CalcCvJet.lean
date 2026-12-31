module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

/-!
# Jet convergence
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

/-- Convergence along the fixed ultrafilter. -/
abbrev Cv {α : Type*} [TopologicalSpace α] (x : ℋ α) (y : α) : Prop :=
  Tendsto @x curU (𝓝 y)

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jets through order `k` at `x` converge to the jet at `y` (includes
regularity, not necessarily convergence of the points themselves). -/
structure CvJet (k : ℕ∞) (f : ℋ (E → F)) (x : ℋ E) (g : E → F) (y : E) : Prop where
  uc : UCAt k f x
  reg : CAt k g y
  cv (w : List ι) (_ : w.length ≤ k) : Cv (pds w f x) (pds w g y)

theorem CvJet.val {k : ℕ∞} {f : ℋ (E → F)} {x : ℋ E} {g : E → F} {y : E}
    (h : CvJet k f x g y) : Cv (f x) (g y) :=
  h.cv [] (by simp)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

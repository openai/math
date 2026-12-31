module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Lead.LeadDef

/-!
# Core data for top energy

The energy mechanism also works with a larger operator class than
standard pseudodifferential operators; only certain *principal parts*
are crucially standard. This file separates the requisite system
properties from the fuller `Good`.

In particular:

* `L` occupies only lower-order positions and needs no principal symbol here.
* `U₀` can occupy both principal and lower-order positions. Accordingly,
  we require a principal part only when `U₀` feeds into `c₀`. That is, we allow
  replacing `U₀` by an operator with principal part, provided they agree on
  all components used by `c₀`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

variable {I J : Type} {X : Indices}

/-- A replacement U for U₀, differing only on components annihilated by c₀. -/
def Adjust (s : Sys I X) (t : ℝ) (U : FOp 3 I X.U₀) : Prop :=
  ∀ i, (∀ u, pr i (U u) = pr i (s.U₀.op t u)) ∨ (∀ x b j, s.c₀ t x b j i = 0)

variable [Fintype I] [Fintype J]

/-- System data used in top energy, before specifying the enlarged
operator class. -/
structure Core (P : Paint) (s : Hy (Sys I X)) : Prop extends Coat P s where
  R : HomGood₂ 0 s.R
  Rinv : HomGood₂ 0 s.Rinv
  D : HomGood₂ 0 s.D
  perturbed : ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≐[sharp] 1 ∧
    Ev (∀ t b z, ‖b‖ ≤ r → z.2 ≠ 0 → Perturbed s t b z)
  leadU₀ (t : Hy ℝ) : ∃ U : Hy (FOp 3 I X.U₀), Ev (Adjust s t U) ∧
    Lead P sharp 0 U (homCut (s.U₀.top t))
  leadU₁ (t : Hy ℝ) : Lead P sharp 1 (s.U₁.op t) (homCut (s.U₁.top t))
  leadV₀ (t : Hy ℝ) : Lead P sharp 0 (s.V₀.op t) (homCut (s.V₀.top t))
  leadV₁ (t : Hy ℝ) : Lead P sharp 1 (s.V₁.op t) (homCut (s.V₁.top t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Energy

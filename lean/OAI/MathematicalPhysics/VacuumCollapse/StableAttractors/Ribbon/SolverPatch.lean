module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverApprox
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.GraphAPI

-- internal

/-!
# Scaled patching of representatives
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

public noncomputable section

open ER

@[expose] def Fields.scale (a : ℝ) (F : Fields) : Fields :=
  ⟨a • F.h, a • F.p, a • F.η⟩

namespace Test

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [fι : Fintype ι]
  {T : Test ι} {p : ℋ P} {g g' : ℋ (P → Tube)} {b : ℋ (P → Incoming)}
  {Q F : ℋ (P → Fields)}

include fι

-- Uniformly work with finite axes, as in Solver.Theorems

set_option linter.unusedSectionVars false in
/-- One may add to a representative a difference of representatives from some
other graph (with the same testing scales), multiplied by a controlled
scalar. Useful for patching common representatives across different plots:
the new graph estimates follow since the difference is negligible with
derivatives. The formula recenters the carrier to keep exact mean zero
*globally*, even on irrelevant sets of the domain (where e.g. an integral
could be zero by convention because the function isn't integrable there). -/
theorem Graph.patch_scaled (hQ : T.Graph p g b Q) (hT : T.Valid)
    {b' : ℋ (P → Incoming)} {F' : ℋ (P → Fields)}
    (h₁ : T.Graph p g' b' F) (h₂ : T.Graph p g' b' F')
    {a : ℋ (P → ℝ)}
    (ha : ∃ n : ℕ, ∀ t : ℋ ℝ, T.At t →
      T.K.g.Sym ⊤ a p (T.w t) (T.K.val ^ n) Mask.simple) :
    T.Graph p g b (fun v =>
      let w := Q v - Fields.scale (a v) (F v - F' v)
      { w with h := Cyc.osc w.h }) := /-impl-/
  Inner.GraphAPI.patch_scaled hQ hT h₁ h₂ ha

end Test

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

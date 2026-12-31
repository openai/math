module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveGear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Temporal modes on punctured space
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {F : Type} [Gear F]

/-- Continuous self-similarity: invariant under all positive dilations. -/
def CSS (f : F) : Prop :=
  ∀ t : ℝ, 0 < t → scale t f = f

/-- `f + i g` transforms as `exp(i ω log r)`. -/
def Mode [AddCommGroup F] [Module ℝ F] (ω : ℝ) (f g : F) : Prop :=
  ∀ t : ℝ, 0 < t →
    scale t f = Real.cos (ω * Real.log t) • f - Real.sin (ω * Real.log t) • g ∧
    scale t g = Real.sin (ω * Real.log t) • f + Real.cos (ω * Real.log t) • g

/-- Period k (in octaves). -/
def Periodic (k : ℕ) (f : F) : Prop :=
  scale (2 ^ k) f = f

/-- Classical smoothness on punctured space, plus representation. -/
def C (n : ℕ∞) : F → Prop :=
  Valid fun f => COn n f ({0}ᶜ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

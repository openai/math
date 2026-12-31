module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIReflection

/-!
# Retarded gauge

Gauges on a past slab, for deviations from the fixed pump
(ADS). We use physical-side fields and double the
gauge inputs. Both equations are imposed off the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open Reflection RM
open scoped FastInstances FastInstances.Normed

/-- The combination `d₀ c + F`. -/
def high (f : ESU → Phase) (p : ESU) :=
  highDiff (fun x => (f x).c) p + (f p).F

def doubledHigh (f : ESU → Phase) :=
  doubled (turnTwo turnLor) (high f)

structure Gauged [Primitive] [StagePt] (t : ℝ) (f : ESU → Phase) : Prop where
  conn : ∀ p : ESU, p.1 ≤ t → ESU.z p ≠ 0 →
    ha₁ (fun x => (doublePhase (f - pump) x).a) p = 0
  potential : ∀ p : ESU, p.1 ≤ t → ESU.z p ≠ 0 →
    hc₂ (doubledHigh (f - pump)) p = (doublePhase (f - pump) p).c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

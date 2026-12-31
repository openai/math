module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStageCost

/-!
# Bounds on raw coefficients

Piecewise smooth bounds, also as scalar multipliers on the temporal lane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open RM Ultra MeasureTheory
open scoped Matrix.Norms.Elementwise

structure TwoSided [HPeriod] (A : Hy ℝ) (f : Hy (ESU → ℂ)) : Prop where
  per : Ev (Per f)
  memLp : Ev (MemLp f ⊤ cylVol)
  bound (p : Hy ESU) : ‖f p‖ ≲ A
  coeff (s : Bool) : ∃ g : Hy (ESU → ℂ), Coeff .base A g ∧
    Ev (∀ p : ESU, onSide s p → f p = g p)
  rough {I : Type} [Fintype I] :
    Rough .base A 0 .T .T (scalarOp (I := I) f)

/-- Split coefficient matrices for `baseMatrix`. -/
def splitBase [StagePt] (s : Bool) (p : ESU) :=
  baseCell (if s then pump p else -(pullPhase .wall pump p)) p

class RawCost [Request] [Design] [Scene] [Stage] [RawKit] : Prop where
  tri (a i j) : TwoSided 1 (fun p => triCoeff p a i j)
  quart (a b i j) : TwoSided 1 (fun p => quartCoeff p a b i j)
  base (i j) : TwoSided kitSize (fun p => baseMatrix p i j)
  splitBase_coeff (s : Bool) : Coeff .base kitSize (splitBase s)
  splitBase_eq :
    Ev (∀ (s : Bool) (p : ESU), onSide s p → splitBase s p = baseMatrix p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

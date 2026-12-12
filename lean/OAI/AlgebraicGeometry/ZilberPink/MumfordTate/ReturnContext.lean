module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnData

/-!
# A context for coarse returns

The supply input for obtaining small arithmetic generators in §M.
We will use this for low loci (including low points).
A chosen mark sets the reference MT group. Packet returns must be
to sector markings with controlled depth and no larger MT group.
Dyadic action uses `MarkedSystems.Anchor`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

variable {i : FI} (X : AffineSystem i)
variable {Z : Hall} (f : Pass Z X.H)

def sectorLocus (m : Z.Mark) (C : ℝ) : Set Z.Mark :=
  {s | X.Here (f.lift s) ∧ ‖X.place (f.lift s)‖ ≤ Real.exp C ∧
    (X.V.fiber (f.lift s)).mt ≤ (X.V.fiber (f.lift m)).mt}

structure ReturnContext (m : Z.Mark) (C : ℝ) : Prop where
  cost : 1 ≤ C
  here : X.Here (f.lift m)
  supply : ReturnEstimates.Supply Z (f.ψ ∘ X.coord) (sectorLocus X f m C) (ReturnEstimates.coarsePrice C)

open Classical in
def gamma : Z.Anchor →* GL X.n ℤ_[2] :=
  if h : (X.V.pull f).toArithmeticSystem.Integral then h.onAnchorZ else 1

def gammaOn (e : TensorExpr) : Z.Anchor →* GL (e.idx X.n) ℤ_[2] :=
  e.eval.comp (gamma X f)

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate

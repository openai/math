module

public import OAI.Analysis.AsymptoticField.FrequencyDefs
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.Analysis.AsymptoticField.GaugeSpace.SingleLayerEquation
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.StackedCells

/-!
# Prerequisites for pivot bounds (RF)

Interface to the frozen-layer velocity estimates, per label,
with natural angle and label coordinates. Work on the closed time span
here. No shutter or prefix restriction.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback

open Analysis.AsymptoticField Set PressureFeedback SymbolAlgebra NonlinearStack DifferentialLayer

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] (w : World I)

/-- Standard band when varying `k` alone. -/
def NonlinearStack.World.Sane (k : I) (a : w.Sym) : Prop :=
  ∀ t ∈ w.U, ∀ x ∈ w.W, ∀ θ : I → 𝓡, StdBandR (fun ξ => a (w.here (t,x,θ + Pi.single k ξ)))

namespace Relay

/-- Price on a state, through all angles. -/
def Pays (t : 𝓡) (x : AsymptoticVector3) (z : State w.Sym) (B : ℝ) : Prop :=
  ∀ θ, ‖A.vec (w.here (t,x,θ)) z.1‖ ≤ B ∧ ‖z.2 (w.here (t,x,θ))‖ ≤ B

/-- Plain pivot estimate. The acceptance filter can impose probe
independence when this estimate applies to the probe average. -/
def Ordinary (x : AsymptoticVector3) (c : Cell w.Sym) (F : Defo w.Sym) (v : Vec w.Sym)
    (stop : 𝓡) (fee : ℝ) (accept : State w.Sym → Prop) : Prop :=
  ∀ Z R, accept Z → c.pivot F v Z = R →
    ∀ t ∈ Icc w.start stop, ∀ B : ℝ, 0 < B →
      (∀ s ∈ Icc w.start t, Pays w s x R B) →
        ∀ θ, ‖A.vec (w.here (t,x,θ)) Z.1‖ ≤ fee * B

/-- Probe-oscillatory estimate on the lag operator.

Here F is already the child deformation, and `rise` the price weight
at the label (not its log). -/
def Resonant (x : AsymptoticVector3) (c : Cell w.Sym) (F : Defo w.Sym)
    (probe : I) (rise : 𝓡 → ℝ) (stop : 𝓡) (fee : ℝ) : Prop :=
  ∀ Z R,
    SPred (fun a => A.avg probe a = 0) Z → VPred (w.Sane probe) Z.1 →
    lagZ c.b c.prim (gram F) (beta F) Z = R →
    ∀ B : ℝ, 0 < B →
      (∀ s ∈ Icc w.start stop, Pays w s x R (B * rise s)) →
        ∀ t ∈ Icc w.start stop, ∀ θ,
          ‖A.vec (w.here (t,x,θ)) Z.1‖ ≤ fee * B * rise t

end Relay
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes

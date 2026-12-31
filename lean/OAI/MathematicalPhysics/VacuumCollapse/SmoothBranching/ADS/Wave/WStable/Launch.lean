module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Focus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PufferOK

/-!
# Launch signal

How to obtain the real launch amplitudes and optical windows when
the continued pump over a block reads the real spacetime metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Lab
open scoped Real

variable [Request] [Design]

@[instance_reducible]
def Signal.diag [Blocks] [Diag] [∀ [Track], Signal] : Signal where
  signal := takeDiagDep (A := Tune) signal

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Signal.diag

variable [Block] [Loom] [OptNorm]

namespace Fabric

variable [Puffer]

structure Runs (f : Fabric) : Prop extends f.Good where
  models : ModelsOn (stamp f.speed.ν f.metric 0) Puffer.g (shell 0 1)
  d0 : Reads f.speed.d0 Puffer.d0
  omega : Reads f.speed.Ω Puffer.ω

structure Shots [SecMetric] [Signal] (f : Fabric) : Prop where
  signal :
    Pack.RapLift (f.x 0) (Tune.data (√(2 * qOpt) • signal)).1
  center {t : K} {τ : Hy ℝ} (ht : Reads t τ) (hτ : Ev (|τ| ≤ 10 / m)) :
    ∃ p : Hy Prism, f.View (t • f.speed.ν) p ∧ Ev (p.Fits Puffer.g τ)

end Fabric

class LaunchTheory [SecMetric] : Prop where
  emit [Puffer] [PufferOK] {f : Fabric} (hf : f.Runs) :
    ∃ _ : Signal, SignalOK ∧ f.Shots

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

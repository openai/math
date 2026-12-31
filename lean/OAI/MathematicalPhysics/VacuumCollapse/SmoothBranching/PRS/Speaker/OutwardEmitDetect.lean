module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Probe.Probe

/-!
# Detecting infinitesimal emission

The news argument needs an open condition on metric tangent data.
The assertion here verifies that condition for **nonzero** emission
tangent vectors from a C¹ album. For PRS VI.D.3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set EAlg
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

def dphys (S : Speaker) (v : Delta) (z : V 4) : Mat 4 4 :=
  Real.exp (sigma z) • fderiv ℝ Reduced.decode (S.u.uncurry z) (v.uncurry z)

class Detect : Prop where
  probe {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      {c : Chords X Y} {d : X → Delta} {v : Y → Delta}
      {k : ℕ} {P T β : ℝ} {W S : Speaker} {y : Y} :
    1000000 ≤ k → W.Station k P β → S.Baseline k T → S.Asym k P W →
    S.Album k T β c d v → c.t y = 0 → ¬ EqOn (v y) 0 (Iio T) →
    G.Probe.LinProbe T (mat ∘ (S.plus (d (c.p y))).phys) ((S.plus (d (c.p y))).dphys (v y))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker

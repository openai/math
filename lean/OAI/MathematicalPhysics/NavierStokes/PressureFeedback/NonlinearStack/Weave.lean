module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver


open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer
open scoped Matrix Matrix.Norms.Elementwise

variable {A : Type} {J : ℕ}

section

variable [CommRing A] [Algebra ℚ A] [TopologicalSpace A]

/-- Criterion on actual forces. `f j` is physical force at node j,
in stack coordinates, before stress correction.
`z.m i` is the sum of the slot launch covector and the integrated
force of the _child_; the parent feels a pushed force. -/
structure Load (w : DifferentialLayer.Stack A J) (z : DifferentialLayer.Run A J)
    (k : Node J) (f : Node J → DifferentialLayer.Vec A) :
    Prop where
  loc (j) : j ≤ k → DifferentialLayer.VPred (w.compactAt j) (f j)
  push (i : Slot J) : i.succ ≤ k →
    f i.castSucc = (w.cell i).push ((w.cell i).h (z.X i).1) ∘ f i.succ
  zero_mean (i : Slot J) : i.succ ≤ k →
    (w.cell i).avg ∘ w.init ∘ z.m i = 0
  rate (i : Slot J) : i.succ ≤ k →
    z.m i = w.init ∘ z.m i +
      w.ei i.castSucc • (w.prim ∘ ((z.F i.succ).1ᵀ *ᵥ f i.succ))

end

namespace Glue

section

variable [CommRing A] (w : DifferentialLayer.Stack A J)

/-- Cumulative launch increment. In forced problems only the
initial values of z.m are used. -/
def seed (z : DifferentialLayer.Run A J) (j : Node J) : DifferentialLayer.Vec A :=
  w.init ∘ w.launchAt z.toFrame j

/-- Momentum criterion. S is stress, r is the launch, f is
an extra force. If f=0 reduces to stack `Momentum`. -/
def Mom (Y : DifferentialLayer.Vec A) (S : DifferentialLayer.Mat3 A)
    (r f : DifferentialLayer.Vec A) : Prop :=
  w.Momentum Y S (r + w.prim ∘ ((DifferentialLayer.jacobian w.dx Y)ᵀ *ᵥ f))

/-- Relative-frame deformation. -/
def rel (Y P : DifferentialLayer.Vec A) : DifferentialLayer.Defo A :=
    (DifferentialLayer.jacobian w.dx Y, DifferentialLayer.jacobian w.dx (w.velocity Y - P))

/-- Relation between run and kinematics at node j.
P is an auxiliary irrotational velocity with gradient B. In absolute
stack applications take both zero. -/
structure Aligned (z : DifferentialLayer.Run A J) (j : Node J)
    (Y P : DifferentialLayer.Vec A) (B : DifferentialLayer.Mat3 A) : Prop where
  pref : DifferentialLayer.VPred (w.pref j) Y
  deform : rel w Y P = z.F j
  vol : (DifferentialLayer.jacobian w.dx Y).det = 1
  prefP : DifferentialLayer.VPred (w.pref j) P
  prefB : DifferentialLayer.MPred (w.pref j) B
  symm : Bᵀ = B
  jacP : DifferentialLayer.jacobian w.dx P = B * DifferentialLayer.jacobian w.dx Y

variable [Algebra ℚ A] [TopologicalSpace A]

/-- Position and relative velocity increment in a slot (stack units). -/
def step (z : DifferentialLayer.Run A J) (i : Slot J) :
    DifferentialLayer.Vec A × DifferentialLayer.Vec A :=
  w.ell i.castSucc • (w.cell i).displ (z.F i.castSucc) (z.X i).1

/-- Position and relative velocity increments from root to node. -/
def offset (z : DifferentialLayer.Run A J) (j : Node J) :
    DifferentialLayer.Vec A × DifferentialLayer.Vec A :=
  Fin.induction 0 (fun i d => d + step w z i) j

/-- Carry a scalar to node j by pulls. -/
def carried (z : DifferentialLayer.Run A J) (j : Node J) (x : A) : A :=
  Fin.induction x (fun i => (w.cell i).pull ((w.cell i).h (z.X i).1)) j

end

variable [Scale] [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]
  [NormedAlgebra 𝓡 A]

/-- Requirements on a run for restoring trajectories and Euler. -/
structure Weave (w : DifferentialLayer.Stack A J) (s : LayerSplice.Stock A) (t : Terms J)
    (z : DifferentialLayer.Run A J) (k : Node J) : Prop extends Done w k z where
  setup : Setup w s t
  region : w.Region z
  bound (i : Slot J) : i.succ ≤ k → s.ins.B (dataAt w z i) (t.p i)

theorem _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Yield.weave
    {w : DifferentialLayer.Stack A J}
    {s : LayerSplice.Stock A} {t : Terms J} {b k z} (h : Yield w s t b k z)
    (hw : Setup w s t) : Weave w s t z k :=
  ⟨h.toDone, hw, h.region, h.bound⟩

end Glue
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes

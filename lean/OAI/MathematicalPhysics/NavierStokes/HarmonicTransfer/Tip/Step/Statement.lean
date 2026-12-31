module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LabelVorticityAndFrameBounds
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.LocalCoordinatesAndGeometricData
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ShellDefs
public import OAI.Analysis.AsymptoticField.VectorOps


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Step

open Analysis.AsymptoticField Set Filter
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Radial cutoff in frame coordinates, to update the far frame only on a
bounded set. -/
def frameCut (r : 𝓡) : AsymptoticVector3 → 𝓡 :=
  rCut (1 + (r + 2)^2) 1

variable [Params]

/-- Velocity field driving the far frame, as a function of the *frame*
position (not the label), when the near/far cutoff length is frozen at
`h`. `w` is physical vorticity. -/
def frameField (r : 𝓡) (p w : AsymptoticVector3 → AsymptoticVector3)
    (h : 𝓡) (z : AsymptoticVector3) : AsymptoticVector3 :=
  frameCut r z • ((jacobianWithin univ p z)⁻¹ *ᵥ NearlyInternal.cBsLo h w (p z))

/-- Near/far cutoff scale at a label. -/
def cut (s : Shape) (x : AsymptoticVector3) := farScale * s.gauge x

/-- Drift of the far frame per unit duration. -/
def frameDot (s : Shape) (p y ω : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  frameField s.radius p (vorticity (chart p y) ω) (cut s x) (x + y x)

/-- Relative velocity on labels. -/
def U (s : Shape) (p y ω : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  (jacobianWithin univ (chart p y) x)⁻¹ *ᵥ
    (NearlyInternal.cBs (vorticity (chart p y) ω) (chart p y x) -
     jacobianWithin univ p (x + y x) *ᵥ frameDot s p y ω x)

/-! ## Cancellation -/

/-- Covariant velocity for the drift. -/
def kin (Φ U : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (jacobianWithin univ Φ x)ᵀ *ᵥ ((jacobianWithin univ Φ x) *ᵥ U x)

structure Drift (s : Shape) (U : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular U
  cap : ∀ ⦃x⦄, s.mark x → s.cap x →
    s.Co x U (‖L x‖ * shortLen x * pe 2)
  safe : ∀ ⦃x⦄, s.mark x → ¬ s.cap x →
    s.Co x U (‖L x‖ * shortLen x * de (-0.95))
  normal : ∀ ⦃x⦄, s.mark x → ¬ s.cap x →
    ∀ v, ‖v‖ < 1 →
    ‖s.normal x v (U (pos x v))‖ ≤ shortLen x * de (-1.45)

structure Induced (s : Shape) (Φ ω U : AsymptoticVector3 → AsymptoticVector3) :
    Prop extends Drift s U where
  div : ∀ ⦃x⦄, s.mark x → ¬ s.cap x → ‖cdiv univ U x‖ ≤ de (-0.94)
  curl : ∀ ⦃x⦄, s.mark x → ¬ s.cap x →
    ‖ccurl univ (kin Φ U) x - ω x‖ ≤ de (-0.94)

/-! ## Interface -/

structure PhysicalVelocity (w : AsymptoticVector3 → AsymptoticVector3) : Prop where
  vel : ∀ x, ‖NearlyInternal.cBs w x‖ ≤ de (-0.9)
  grad : ∀ x, ‖jacobianWithin univ (NearlyInternal.cBs w) x‖ ≤ pe 2
  vac : ∀ x, ‖w x‖ ≤ de (-2) → ‖jacobianWithin univ (NearlyInternal.cBs w) x‖ ≤ de (-0.9)
  ext : ∀ x, 1 < ‖x‖ → ‖NearlyInternal.cBs w x‖ ≤ de (-1.78)

structure Velocity (s : Shape) (R : ℝ) (p y ω : AsymptoticVector3 → AsymptoticVector3) : Prop where
  physical : PhysicalVelocity (vorticity (chart p y) ω)
  tame : s.Tame R (de (-1.775)) (frameDot s p y ω)
  induced : Induced s (chart p y) ω (U s p y ω)

/-- Through a plot (e.g. during the signature argument) we use analyticity
of the velocity in moving coordinates inside, and in fixed coordinates
outside. -/
structure VelocityPlot (s : Shape) (p y ω : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  exterior : ∀ x, 1 < ‖x‖ →
    Disc (fun z => NearlyInternal.cBs (vorticity (chart (p z) (y z)) (ω z)) x)
  frame : ∀ x, Disc (fun z => frameDot s (p z) (y z) (ω z) x)
  drift : ∀ x, ‖x‖ ≤ 1 → Disc (fun z => U s (p z) (y z) (ω z) x)

/-- When the cutoff is constant, we can regard the frame drift as depending
just on frame position. Even conjugate out an idle rotational twist.
The field is smooth if the remaining pose is smooth; the twist need not be. -/
structure SlowField (s : Shape)
    (p y ω slow twist : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular (frameField s.radius slow (vorticity (chart p y) ω) farScale)
  jet : ∀ x, JetBound {v | ‖v‖ ≤ ‖farScale‖}
    (frameField s.radius slow (vorticity (chart p y) ω) farScale) x (de (-1.77))
  eq_vel (x) :
    jacobianWithin univ twist (x + y x) *ᵥ frameDot s p y ω x =
      frameField s.radius slow (vorticity (chart p y) ω) farScale (twist (x + y x))

end HarmonicTransfer.Tip.Step

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Weave
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer
open scoped Matrix Matrix.Norms.Elementwise

open MovingDomain Set
open scoped FastCol

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3

namespace Glue

/-- Physical part of the PDE criterion for the symbolic momentum correspondence.
Does not check injectivity or ambient velocities. -/
structure Evolves (U : Set 𝓡) (Ω : Set AsymptoticVector3) (t : 𝓡)
    (Y : ST → AsymptoticVector3) (σ : ST → AsymptoticMatrix3)
      (m : AsymptoticVector3 → AsymptoticVector3) (f : ST → AsymptoticVector3) : Prop where
  vol : ∀ p ∈ U ×ˢ Ω, (frame Y p).det = 1
  eqn : ∀ p ∈ U ×ˢ Ω,
    curlY Y (MovingDomain.dot (MovingDomain.dot Y)) p = curlY Y (f - sdivY Y σ) p
  launch : ∀ x ∈ Ω,
    ccurl univ (fun a => (frame Y (t, a))ᵀ *ᵥ MovingDomain.dot Y (t, a)) x = ccurl univ m x

/-- Euler criterion. h = imposed physical field (time and physical position).
f = extra force, in addition to negative stress divergence. m = launch data. -/
def Active (U : Set 𝓡) (Ω : Set AsymptoticVector3) (t : 𝓡)
    (K : Set ST) (h : ST → AsymptoticVector3)
      (Y : ST → AsymptoticVector3) (σ : ST → AsymptoticMatrix3)
    (m : AsymptoticVector3 → AsymptoticVector3) (f : ST → AsymptoticVector3) : Prop :=
  Euler (U ×ˢ Ω) K Y (h ∘ along Y) (f - sdivY Y σ) ∧
  Starts (U ×ˢ Ω) Y (MovingDomain.dot Y) t m

/-- Image and exterior flow unchanged, outside the image of label region C. -/
structure Undisturbed (S C : Set ST) (Y Z : ST → AsymptoticVector3) : Prop where
  outside : EqOn Z Y (S \ C)
  image : along Z '' S = along Y '' S
  image_core : along Z '' C = along Y '' C
  exterior : EqOn (glow S Z (MovingDomain.dot Z)) (glow S Y (MovingDomain.dot Y)) (along Y '' C)ᶜ

end Glue

variable {I : Type} [Fintype I] [DecidableEq I] {w : World I} {J : ℕ}

namespace Score

variable (s : Score w J)

/-- Scale deformation gradient from natural to stack units. -/
def jacScale (F : AsymptoticMatrix3) : AsymptoticMatrix3 :=
  Matrix.of fun i j => (s.d0 * s.diag j) * F i j

/-- Scale covector from natural to stack units. -/
def covScale (r : AsymptoticVector3) : AsymptoticVector3 :=
  fun j => (s.d0 ^ 2 * s.diag j) * r j

/-- Inverse of covScale. -/
def covUnscale (r : AsymptoticVector3) : AsymptoticVector3 :=
  fun j => (s.d0 ^ 2 * s.diag j)⁻¹ * r j

/-- Read a position, velocity, force etc. in physical units, extended by zero. -/
def physical (f : DifferentialLayer.Vec w.Sym) (p : SymbolAlgebra.Pt I) : AsymptoticVector3 :=
  s.d0⁻¹ • w.padV f p

/-- Read a launch covector. -/
def covector (r : DifferentialLayer.Vec w.Sym) (p : SymbolAlgebra.Pt I) : AsymptoticVector3 :=
  s.covUnscale (w.padV r p)

/-- Read a stress symbol. -/
def stressAt (S : DifferentialLayer.Mat3 w.Sym) (p : SymbolAlgebra.Pt I) : AsymptoticMatrix3 :=
  (s.d0 ^ 2)⁻¹ • w.padM S p

/-- Stack symbols of position and deformation of an angle-independent field. -/
def tag (Y : ST → AsymptoticVector3) : DifferentialLayer.Vec w.Sym :=
  w.writeV (aside (s.d0 • Y))

def tagFrame (Y : ST → AsymptoticVector3) : DifferentialLayer.Mat3 w.Sym :=
  w.writeM (aside (s.jacScale ∘ frame Y))

/-- Leaf trajectory built on a root Y (or intermediately, trajectory at node j). -/
def lay (z : DifferentialLayer.Run w.Sym J) (Y : ST → AsymptoticVector3)
    (j : Node J) : SymbolAlgebra.Pt I → AsymptoticVector3 :=
  aside Y + s.physical (Glue.offset s.stack z j).1

/-- Launch increment (read at w.start). -/
def badge (z : DifferentialLayer.Run w.Sym J) (j : Node J) : SymbolAlgebra.Pt I → AsymptoticVector3 :=
  s.covector (Glue.seed s.stack z j)

/-- Root data for trajectory restoration. P: irrotational correction velocity;
zero if not using relative kinematics. -/
structure Root (z : DifferentialLayer.Run w.Sym J) (Y P : ST → AsymptoticVector3) : Prop where
  nice : w.Nice (aside Y)
  niceP : w.Nice (aside P)
  vol : ∀ p ∈ w.U ×ˢ w.W, (frame Y p).det = 1
  curl : ∀ p ∈ w.U ×ˢ w.W, curlY Y P p = 0
  F : z.F 0 = (s.tagFrame Y, s.tagFrame (MovingDomain.dot Y - P))

end Score

namespace Glue

/-- Support condition for restoring modifications on an inner workspace.
`K` is for the Eulerian velocity law.
No closure assumption on `K` (Current's Inset will suffice). -/
structure Stage (s : Score w J) (Ω : Set AsymptoticVector3) (K : Set ST) : Prop where
  openU : OpenRep w.U
  openW : OpenRep w.W
  sub : w.W ⊆ Ω
  core : w.U ×ˢ s.core ⊆ K
  inset : Inset w.W s.core

/-- PDE restoration result at one node. -/
structure Played (s : Score w J) (z : DifferentialLayer.Run w.Sym J)
    (Ω : Set AsymptoticVector3) (K : Set ST)
    (h Y : ST → AsymptoticVector3) (m : AsymptoticVector3 → AsymptoticVector3)
      (j : Node J) (f : DifferentialLayer.Vec w.Sym)
    (b : I → 𝓡) : Prop where
  quiet : Undisturbed (w.U ×ˢ Ω) (w.U ×ˢ s.core) Y (sample s.phase.theta b (s.lay z Y j))
  start : EqOn (freeze (sample s.phase.theta b (s.lay z Y j)) w.start) (freeze Y w.start) Ω
  active : Active w.U Ω w.start K h (sample s.phase.theta b (s.lay z Y j))
    (sample s.phase.theta b (s.stressAt (s.stack.stress z j)))
    (m + freeze (sample s.phase.theta b (s.badge z j)) w.start)
    (sample s.phase.theta b (s.physical f))

end Glue
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes

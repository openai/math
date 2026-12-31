module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIReflection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySlab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastPeriod

/-!
# Background and histories

Geometric specifications used for the action during reversal.
All compact fields are represented by smooth extensions; a condition
restricted to the physical half-slab uses only those values there.

`StageOK`: global smooth pump on the time circle, regularity of
relevant coefficients after doubling, quantitative smallness.
`StageActive`: additional properties in the time interval of interest.
`Book`: a history from the pump with an artificial launch followed
by actual evolution. `paper`: physical state (perturbation).
The additional gauge conditions on histories are specified separately.

Compare ADS `xlocal.3–5`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years Reflection Set CEFE
open scoped Matrix.Norms.Elementwise ContDiff FastInstances FastInstances.Normed

/-! ### Reflected completions of the solder -/

/-- Reflect without the extra sign on the connection. -/
def otherConn (f : ESU → Phase) :=
  Reflection.pull .wall (turnOne turnAlg) (fun p => (f p).a)

def otherSolder (f : ESU → Phase) (p : ESU) : Mat 4 4 :=
  legsMat (legs (ESU.A₀ + otherConn f p))

def bothSolder (f : ESU → Phase) (p : ESU) : Mat 4 4 :=
  if 0 ≤ ESU.z p then (f p).solder else otherSolder f p

/-! ### Global specifications -/

structure Background [RM.Period] (f : ESU → Phase) : Prop where
  per : RM.Per f
  smooth : Cm ESU ∞ f
  good : ∀ p, (f p).Good p
  c_zero : ∀ p, (f p).c = 0
  inversion : pullPhase .inversion f = f
  conn_eq : ∀ p, ESU.z p = 0 → (f p).a = otherConn f p
  solder_eq (w : List (Fin 4)) (hw : w.length ≤ 2) (p : ESU) (hz : ESU.z p = 0) :
    Ederivs w (fun x => (f x).solder) p = Ederivs w (otherSolder f) p

class StageOK [Request] [Design] [Scene] [Stage] : Prop where
  background : Ev (Background pump)
  small (w : List (Fin 4)) :
    Ev (∀ p, ‖Ederivs w pump p‖ ≤ M ^ (0.483 : ℝ))

/-! ### Active specifications -/

open Matrix in
/-- Projection onto wall tangent at an equatorial point. -/
def tangent (p : ESU) : Mat 4 4 :=
  ((1 : ℝ) / 2) • (1 + Reflection.rot4 p.2)

/-- Reflection condition on tangential trace. -/
def traceOne (p : ESU) (a : Frm LorAlg) : Prop :=
  pull₁ (tangent p) a = pull₁ (tangent p) (turnOne turnLor p.2 a)

def traceTwo (p : ESU) (x : Two LorAlg) : Prop :=
  pull₂ (tangent p) x = pull₂ (tangent p) (turnTwo turnLor p.2 x)

/-- Curvature of split connection. -/
def curvature (f : ESU → Phase) (p : ESU) :=
  let u x := (toSplit f x).U
  Ed₁ u p + tSquare (u p)

/-- Wall conditions on active pump, including flatness of its shadow. -/
structure BackgroundWall (f : ESU → Phase) (p : ESU) : Prop where
  trace : traceTwo p (f p).F
  flat : pull₂ (tangent p) (curvature f p) = 0
  h_zero : (residual f p).H = 0

def active [Request] [Design] [Moment] [Tempo] : Set ℝ :=
  Icc (-2 * L) (fullT + 3 * L)

class StageActive [Request] [Design] [Scene] [Pace] [Stage] : Prop where
  wall : Ev (∀ p : ESU, p.1 ∈ active → ESU.z p = 0 → BackgroundWall pump p)
  error (w : List (Fin 4)) (j : ℕ) :
    Ev (∀ p ∈ iSlab active, ‖Ederivs w (residual pump) p‖ ≤ m ^ j)

/-! ### Histories -/

structure Edge (p : ESU) (x : Phase) : Prop where
  vanishes : pull₁ (tangent p) x.a = 0
  c : traceOne p x.c
  f : traceTwo p x.F

variable [StagePt]

/-- History through time `t`, actual after `t0`. -/
structure Book (t0 t : ℝ) (f : ESU → Phase) : Prop where
  smooth : Cm ESU ∞ f
  before : EqOn f pump (iSlab (Iic 0))
  good : ∀ p ∈ iSlab (Iic t), (f p).Good p
  wall : ∀ p : ESU, p.1 ≤ t → ESU.z p = 0 → Edge p (f p - pump p)
  actual : ∀ p ∈ iSlab (Icc t0 t), residual f p = 0

def paper (f : ESU → Phase) : ESU → State := graph (f - pump)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

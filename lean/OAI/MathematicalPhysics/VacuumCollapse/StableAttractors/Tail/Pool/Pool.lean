module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Deep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitGood

/-!
# Cold comoving shell tests in a wedge

For V H3 and stripe upgrade. Parameters, points and costs.
Tests deliberately local to the *interior*, sparing any care with equations up to a
boundary in the actual energy estimate. In using the result up to a closed boundary,
one can then pass to the limit with sufficient a priori smoothness.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail

set_option autoImplicit false

open Filter Topology

open Wedge Cyl Wave Set

/-- Setup for shell tests. -/
structure Pool where
  G : Gauge
  c : Source.Config
  b : Rates
  S : ℋ Slow
  I : ℋ (Set ℝ)

namespace Pool

variable (P : Pool)

abbrev D : ℋ Drum := P.S.toDrum
abbrev R : ℋ ℝ := P.S.R

structure Good : Prop where
  rates : Source.Good P.c P.b
  slow : GoodSlow P.G P.S
  rate : Ev (P.D.b = P.b)
  past : Ev (Past P.I)

/-- Event on a cold, lit shell in comoving coordinates. -/
structure Spot where
  ref : ℋ ℝ
  x : ℋ (X 4)
  pos : P.G.Dom (X.tail x) 1
  lit : P.G.Dom (1 : ℋ ℝ) ‖X.tail (X.tail x)‖
  cold : ¬ P.G.Dom (1 : ℋ ℝ) (depth P.b ref (x 0))
  time : Ev (x 0 ∈ P.I)

namespace Spot

variable {P} (z : P.Spot)

abbrev t : ℋ ℝ := z.x 0
abbrev d : ℋ ℝ := depth P.b z.ref z.t
abbrev map : ℋ (X 4 → X 4) := com focus P.b z.ref
abbrev y : ℋ (X 4) := z.map z.x
abbrev cap : ℋ (X 4) := twoCap P.b z.d P.R (P.S.wid z.y)

def Open : Prop := Ev (z.y ∈ interior P.D.wedge)
def Closed : Prop := Ev (z.y ∈ P.D.wedge)

/-- Shell for local estimates of coefficients (zero parameter variation). -/
def soft : Shell 1 :=
  ⟨P.G, ⊤, P.c, P.b, z.ref, 0, z.x, 1, 1, 1, .simple⟩

/-- Shell for local estimates of residuals (possibly varying). -/
def hard (pc : ℋ ℝ) : Shell 1 := { z.soft with R := P.R, cap := z.cap, pc := fun _ => pc }

/-- Tail estimate. -/
def At {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞) (f : ℋ (X 4 → E)) (s : ℋ ℝ) : Prop :=
  P.G.Sym k (f ∘ z.map) z.x z.cap s

end Spot

variable {ι : Type} [Fintype ι]
local notation "Fld" => X 4 → ι → ℝ
local notation "Axis" => ℝ → Coeff ι

variable {P}

/-- Coefficient test at a shell event (open or closed as appropriate).
Unit caps as needed for all-derivative control of the error. -/
def Spot.Models (z : P.Spot) (L : ℋ (LinearEq ι)) (axis : ℋ (Axis)) : Prop :=
  ∃ g g₀ : ℋ GField,
    z.soft.WaveInput (fun _ => g) (fun _ => g₀) (fun _ => L) (fun _ => axis)

def lhs (L : LinearEq ι) (u : Fld) (x : X 4) :=
  pds [0, 0] u x - (L x).acc u x

variable [DecidableEq ι]

def ind (b : Rates) (axis : Axis) (t : ℝ) := matOp (Source.indicial b (axis t))

variable (P)

/-- Growth estimate on the indicial flow along the axis. -/
def Growth (axis : ℋ (Axis)) (r : ℝ) : Prop :=
  ∀ s t : ℋ ℝ, Ev (s ≤ t ∧ t ∈ P.I) →
    P.G.Dom (Ode.prop (ind P.b axis) s t) (Real.exp (r * (t-s)))

/-- Tests to upgrade the tail on cold shells, allowing an arbitrary envelope. -/
structure Deep (u : ℋ (Fld)) (L : ℋ (LinearEq ι)) (axis : ℋ (Axis))
    (w : ℋ (ℝ → ℝ)) (N n : ℝ) : Prop where
  range : 0 < N ∧ N + 30 ≤ n
  envelope : Envelope P.G P.b.κ P.I w
  model (z : P.Spot) : z.Open → z.Models L axis
  growth : P.Growth axis ((N-1)*P.b.κ)
  vanishes (z : P.Spot) : z.Open → Ev (P.D.v z.y < P.D.lo (P.D.θ z.y)) →
    Ev (u =ᶠ[𝓝 z.y] 0)
  low (z : P.Spot) : z.Open → P.G.Dom (u z.y) (w z.t * z.d ^ (N+30))
  crude (z : P.Spot) : z.Open → P.G.Sym ⊤ u z.y (fun _ => P.R / z.d) (w z.t)
  rhs (z : P.Spot) : z.Open → ∀ k : ℕ,
    z.At (k+2) u (w z.t * P.R^4 * z.d ^ (N+5)) →
    z.At k (lhs L u) (w z.t * z.d ^ (n-1))

end Pool

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail

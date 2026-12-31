module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.AngleAPI


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RotatingShear

open Analysis.AsymptoticField MaterialKernel Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Decode

/-! ### Kinematics -/

abbrev Flow := 𝓡 → AsymptoticVector3 → AsymptoticVector3

def dt (f : Flow) (t : 𝓡) (z : AsymptoticVector3) : AsymptoticVector3 :=
  dirDerivWithin univ (1 : 𝓡) (fun s ↦ f s z) t

/-- Velocity data on the central windows. -/
structure Fields where
  /-- A smooth representative of the nominal velocity. -/
  H : Flow
  /-- Velocity variation including time weight, in the raw frame. -/
  U : Flow
  /-- Nominal velocity gradient at samples; indexed by label. -/
  B : 𝓡 → AsymptoticVector3 → AsymptoticMatrix3

variable (a : Aperture) (m : Motion) (W : Window)

/-- Samplewise conditions on the velocity data and low motion bounds. -/
structure AtSample (b : Fields) (t : 𝓡) (x : AsymptoticVector3) : Prop where
  pos : ‖m.F t x‖ ≤ exp a.d
  vel : ‖dt m.F t x‖ ≤ exp a.d
  posVar : ‖m.Y t x‖ ≤ exp a.d
  velVar : ‖dt m.Y t x‖ ≤ exp a.d
  velApprox : ‖dt m.F t x - b.H t (m.F t x)‖ ≤ exp (-W.δ)
  gradApprox : ‖b.B t x - jacobianWithin univ (b.H t) (m.F t x)‖ ≤ exp (-W.δ)
  velRate : ‖dt b.H t (m.F t x)‖ ≤ exp a.d
  tangent : A' m t x = b.B t x * m.A t x
  variation : dt m.Y t x = b.U t (m.F t x) + b.B t x *ᵥ m.Y t x

structure Kinematics (b : Fields) : Prop where
  reg : Regular (Function.uncurry b.H)
  band : ∀ x ∈ a.core, Band W (fun t ↦ b.B t x) (exp a.d)
  sample : ∀ x ∈ a.core, ∀ t ∈ W.span, AtSample a m W b t x

structure Gauge where
  g : Generator
  T : 𝓡 → AsymptoticVector3

def Gauge.T' (G : Gauge) : 𝓡 → AsymptoticVector3 := dirDerivWithin univ (1 : 𝓡) G.T

structure GaugeBound (ws : Bool → Window) (G : Gauge) : Prop where
  linear : ‖G.g‖ ≤ exp (2 * 10^6 * a.d)
  reg : Regular G.T
  offset : ∀ i, ∀ t ∈ (ws i).span, ‖G.T t‖ ≤ exp (2 * 10^6 * a.d)
  rate : ∀ i, ∀ t ∈ (ws i).span, ‖G.T' t‖ ≤ exp (2 * 10^6 * a.d)

/-- Velocity signal to be recovered, after clock correction. -/
def corrected (r : 𝓡 → 𝓡) (b : Fields) : Flow :=
  fun t z ↦ b.U t z - (m.clock t • b.H t z + r t • dt b.H t z)

/-- Ambiguity allowed by kinematics. -/
def response (b : Fields) (G : Gauge) : Flow :=
  fun t z ↦ G.g 4 • b.H t z + G.g.age t • dt b.H t z +
    G.g.mat *ᵥ b.H t z -
    jacobianWithin univ (b.H t) z *ᵥ (G.g.mat *ᵥ z + G.T t) + G.T' t

/-! ### Pilots

Finite family of early moments with rank hypotheses on their Jacobians.
The wedge hypothesis allows synchronization by a first order compatibility
test; it doesn't require second label derivatives of the unknown gauge.
All moment functions and rank conditions here are in label coordinates.
-/

def column (g : Generator) : Flow :=
  fun t x ↦ g.mat *ᵥ m.F t x + g.age t • dt m.F t x

/-- Source column: relabeled and clock-corrected position variation. -/
def inputColumn (r : 𝓡 → 𝓡) (v : AsymptoticVector3 → AsymptoticVector3) : Flow :=
  fun t x ↦ m.Z v t x - r t • dt m.F t x

/-- Label Jacobian of a generator column. -/
def columnJac (g : Generator) (x : AsymptoticVector3) (t : 𝓡) : AsymptoticMatrix3 :=
  g.mat * m.A t x + g.age t • A' m t x

/-- Nine probes, measuring all three components each. -/
abbrev Spot := Fin 3 × Fin 3

abbrev Pixel := Spot × Fin 3

/-- An array of 1-forms, one per pixel. -/
abbrev Forms := Pixel × Fin 3 → 𝓡

structure Pilot where
  test : Spot → 𝓡 → 𝓡

def Pilot.image (p : Pilot) (x : AsymptoticVector3) (g : Generator) : Forms :=
  fun ((s, i), k) ↦ W.pair (p.test s) fun t ↦ columnJac m g x t i k

/-- Coercivity after alternating. -/
def WedgeRank (R : Generator → Forms) : Prop :=
  ∀ (u : Fin 3 → Generator) (c : ℝ), 0 ≤ c →
    (∀ i j s, ‖R (u i) (s, j) - R (u j) (s, i)‖ ≤ c) →
    ‖u‖ ≤ exp a.d * c

def microDirs : Set AsymptoticVector3 :=
  {v | ‖v‖ ≤ exp (-1000 * a.q)}

/-- Two windows with shared probes; `false` denotes the strong window.
For pilot measurements in that window we include the wedge condition and
very fine spatial jets on the columns, allowing arbitrary relabeling `v` of
controlled jet for the source column. -/
structure PilotOK (ws : Bool → Window) (r : 𝓡 → 𝓡) (p : Pilot) : Prop where
  test : ∀ i s, Test (ws i) (p.test s)
  same : ∀ i s (f : 𝓡 → AsymptoticVector3), Regular f →
    (ws false).pair (p.test s) f = (ws i).pair (p.test s) f
  wedge : ∀ x ∈ a.core, WedgeRank a (p.image m (ws false) x)
  column_jet : ∀ x ∈ a.core, ∀ t ∈ (ws false).span, ∀ j,
    JetBound (microDirs a) (column m (asymptoticUnitVec j) t) x (exp (10 * a.d))
  input_jet : ∀ x ∈ a.core, ∀ t ∈ (ws false).span, ∀ v,
    JetBound (microDirs a) v x (exp a.d) →
    JetBound (microDirs a) (inputColumn m r v t) x (exp (10 * a.d))

/-! ### Capture and recovery -/

def width : 𝓡 := cpowN (-2 * a.w)

structure Capture where
  window : Bool → Window
  r : 𝓡 → 𝓡
  pilot : Pilot
  fields : Fields

structure ScanOK (C : Capture) : Prop where
  strong : 10^11 * a.q ≤ (C.window false).δ
  ordered : ∀ b, (C.window b).δ ≤ (C.window false).δ
  window : ∀ b, WindowHyp a m (C.window b) C.r
  pilot : PilotOK a m C.window C.r C.pilot

structure Valid (C : Capture) : Prop extends ScanOK a m C where
  fields : ∀ b, Kinematics a m (C.window b) C.fields

def Read (G : Gauge) (C : Capture) (b : Bool) (x : AsymptoticVector3) : Prop :=
  Weak (C.window b)
    (fun t ↦ corrected m C.r C.fields t (m.F t x) - response C.fields G t (m.F t x))
    (exp (-0.99 * (C.window b).δ))

end Decode
end StableCascade.RotatingShear

end

end OAI.MathematicalPhysics.NavierStokes

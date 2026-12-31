module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PortScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Calculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

/-!
# Response distributions in a test scope

See Hi1–2 and V.I. In particular:

* We take testers on wave **acceleration**, thus on a time-bounded
  input we can use plain seam/slab theory.
* The stress conversion gives the adjoint dark field (a chamber
  metric variation), to be used e.g. in the vacuum Ward identity.
* The outgoing reading for an unstable tester integrates that field's
  contribution forward to just outside the horizon. This is specified
  by distribution identities so it's not limited to the smooth ports.

This file defines the objects, and some input conditions also used
in estimates. As in `Scope`, there are as yet no requirements on the
station. Contracts and proofs will require such hypotheses.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set SmoothBranching.Ultra SmoothBranching.Distr SmoothBranching.Bichar Branching.EAlg SmoothBranching.EAlg
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ

/-! ## Acceleration inputs -/

/-- Time shifted by T, independently of the station period. -/
def shiftForce (T : ℝ) (f : Ground G) : Ground G := fun t => f (t+T)

def Past (s : ℝ) (f : Ground G) : Prop := ∀ t, t ≤ s → f t = 0
def Future (s : ℝ) (f : Ground G) : Prop := ∀ t, s ≤ t → f t = 0

/-- Compact in time, torus smooth. -/
def Brief (f : Ground G) : Prop :=
  Ha.Profile ⊤ f ∧ (∃ s, Past s f) ∧ ∃ s, Future s f

def RetForce (f : Ground G) : Prop :=
  Ha.Profile ⊤ f ∧ ∃ s, Past s f

def FullForce (r : ℝ) (f : Ground G) : Prop :=
  Ha.Profile ⊤ f ∧
  ∀ x : Hy (V 4), AllJetAt .base (Real.exp (r * x 0)) f.uncurry x

structure TameRet (β : Budget) (f : Hy (Ground G)) : Prop where
  profile : Ev (Ha.Profile ⊤ f)
  past : ∃ s : ℝ, Ev (Past s f)
  jets (x : Hy (V 4)) : x 0 ≲ 1 → AllJetAt β 1 f.uncurry x

structure TameBrief (β : Budget) (f : Hy (Ground G)) : Prop extends TameRet β f where
  future : ∃ s : ℝ, Ev (Future s f)

structure TameFull (β : Budget) (r : ℝ) (f : Hy (Ground G)) : Prop where
  full : Ev (FullForce r f)
  jets (x : Hy (V 4)) : AllJetAt β (Real.exp (r * x 0)) f.uncurry x

/-! ## The two sides of the PBH test -/

inductive Side
  | receive
  | send
  deriving DecidableEq

namespace Scope

variable {e : Cal.Env} {n : ℕ} (b : Scope e n)

def area : Side → Set (V 4)
  | .receive => b.inside
  | .send => b.heart

def region : Side → Set Sky
  | .receive => b.recv
  | .send => {z | z ∈ b.send ∧ z.1 ∈ b.heart}

/-- A choice of extension for testing physical-chamber acceleration
(the only requirements we will use are for spatially and temporally
compact smooth tests). -/
def extend (h : V 4 → G) : Ground G :=
  Classical.epsilon fun f => Brief f ∧ EqOn f.uncurry h b.closedInside

def tester (L : Ground G → ℝ) : Sq (V 4 → G) :=
  reg (dotRealize (fun h => L (b.extend h)) univ)

section
variable [Tracks]

/-- Unstable-output tester. `v` is a row. -/
def testerB (v : V n) : Sq (V 4 → G) :=
  b.tester (fun f => b.B f ⬝ᵥ v)

/-- Retarded reading tester. -/
def testerR (z : Sky) : Sq (V 4 → G) :=
  b.tester (fun f => b.read (b.ret f) z)

/-- Green reading tester. -/
def testerG (z : Sky) : Sq (V 4 → G) :=
  b.tester (fun f => b.read (b.green f) z)

end

/-- Metric perturbation represented by a tester, as chamber components.
Use around closed inside off the tip. -/
def adjoint (T : V 4 → G) (x : V 4) : G :=
  Real.exp (2 * x 0) • (((Reduced.normE (b.τ.u.uncurry x))⁻¹)ᵀ *ᵥ T x)

def hSend [Tracks] (v : V n) : Sq (V 4 → G) :=
  b.adjoint (b.testerB v)

def hRecv [Tracks] (v : V n) : V 4 → G :=
  (b.s.portVary (b.mode v)).1

/-! ## Port coefficients

Used under the integrals along a ray. The send coefficient acts on
testers (via dot product); it will account for an emission in the form
of a line source. The receive coefficient acts on the field perturbation
in reduced variables.
-/

def emitCoef (z : Sky) (t : ℝ) : G :=
  let a := z.atTime b.g t
  (2 * Real.exp (2*t - 2*z.t)) •
    ((Reduced.normE (b.τ.u.uncurry a.1))⁻¹ *ᵥ Sky.src b.g a)

def receiveCoef (z : Sky) (t : ℝ) : G :=
  let a := z.atTime b.g t
  fun i => -(Sky.src b.g a ⬝ᵥ
    ten (fderiv ℝ Reduced.decode (b.τ.u.uncurry a.1) (Pi.single i 1)))

/-! ## Outgoing segments -/

/-- Ray to the exterior, in a region of smooth coefficients.
Absolute terminal time. We'll need segments that stop just after a
crossing, not the longer ones all the way to the outer rim. -/
structure Segment (z : Sky) (t : ℝ) : Prop where
  pos : z.t < t
  ne : z.2 ≠ 0
  through : Through b.g (b.punctured ∩ {x | rad (sp x) < 0.12}) z.t z.phase t
  outside : 0 < b.sheet.gap (z.atTime b.g t).1
  sm (u) : u ∈ Icc z.t t →
    Sm b.g (z.atTime b.g u).1 ∧ Sm b.τ.u.uncurry (z.atTime b.g u).1

/-- Outgoing integral through elapsed time s. -/
def outgoing (h : V 4 → G) (s : ℝ) : Sky → ℝ :=
  avg (Icc 0 s) fun z : Sky × ℝ =>
    let a := z.1.atTime b.g (z.1.t + z.2)
    Sky.src b.g a ⬝ᵥ h a.1

def Sends (h : Sq (V 4 → G)) (y : Sq (Sky → ℝ)) : Prop :=
  ∀ z ∈ b.send,
    ((∀ s, b.Segment z (z.t+s) → y =ᵈ[z] b.outgoing h s) ∧
    (z.1 ∉ b.closedInside → y =ᵈ[z] 0))

variable [Tracks]

/-- Read a mode. -/
def yRecv (v : V n) : Sky → ℝ := b.read (b.mode v)

/-- Outgoing reading (choosing a representative). -/
def ySend (v : V n) : Sq (Sky → ℝ) :=
  reg (Classical.epsilon (α := Sq (Sky → ℝ)) (b.Sends (b.hSend v)))

/-- Send response. Includes the weight relating metric variation to the
emission coefficient. -/
def S (z : Sky) : V n :=
  fun i => 2 * Real.exp (-2 * z.t) * value (b.ySend (Pi.single i 1)) z

def responses : Responses n := ⟨b.A, b.C, b.S⟩

/-- Receive PBH test only. -/
def Listen : Prop :=
  ∀ v : V n, (∀ z ∈ b.O, DarkAt b.g (fun a => b.C a ⬝ᵥ v) z) → v = 0

def PBH : Prop := b.responses.PBH b.g b.O

def Dark (side : Side) (v : V n) : Prop :=
  let r := match side with
    | .receive => b.C
    | .send => b.S
  ∀ z ∈ b.O, DarkAt b.g (fun a => r a ⬝ᵥ v) z

def darkSpace (side : Side) : Submodule ℝ (V n) :=
  Submodule.span ℝ {v | b.Dark side v}

end Scope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

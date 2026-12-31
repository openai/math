module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def

/-!
# Ray paths and the path criterion (definitions), Far.2

Criteria to ensure spectral purification. Good nodes are frequencies near carriers.
Besides a short-time frequency bound, the kinematic argument (Far.3) must check:
* Goodness is invariant forward on free legs.
* The graph of legs that stay bad has bounded normalized flight time.

We test **characteristic** legs with continuous velocity control errors.
Chains use a single instantaneous "kick" between legs. The bounds are for
all such chains, externally finite with no a priori bound on their length.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

set_option autoImplicit false

inductive Test where
  | coarse
  | fine

/-- Localization threshold exponent (in fine, also the target envelope cap). -/
def Test.target : Test → ℝ
  | coarse => 0.92
  | fine => 0.05

/-- Leg control and kick position error exponent. -/
def Test.d : Test → ℝ
  | coarse => 0.30
  | fine => 0.01

/-- A phase point. In coarse mode q is always the low charge, ξ the actual
(test) frequency; in fine mode ξ is the residual after subtracting q. -/
structure Node (α : Type) where
  q : ℋ α
  x : ℋ (X 4)
  ξ : ℋ (X 4)

/-- Data for a characteristic leg on an interval [a,b] of length O(log K). -/
structure Leg (α : Type) where
  q : ℋ α
  sign : ℝ
  a : ℋ ℝ
  b : ℋ ℝ
  x : ℋ (ℝ → X 4)
  ξ : ℋ (ℝ → X 4)

variable {α : Type}

def Node.time (z : Node α) : ℋ ℝ := z.x 0

namespace Leg

variable (L : Leg α)

def node (t : ℋ ℝ) : Node α := ⟨L.q, L.x t, L.ξ t⟩

def start : Node α := L.node L.a

def stop : Node α := L.node L.b

def full (c : ℋ (Carrier α)) : ℋ (ℝ → X 4) :=
  fun t => L.ξ t + c.grad L.q (L.x t)

def future (c : ℋ (Carrier α)) : ℋ (ℝ → Ray.Phase 3) :=
  fun t => (X.tail (L.x t), L.sign • X.tail (L.full c t))

end Leg

/-- Shifted wave Hamiltonian from phase gradient θ. -/
def qwave (g : X 4 → Mat 4) (θ : X 4 → X 4) (z : Ray.Phase 4) : ℝ :=
  (g z.1).inv.bil (z.2 + θ z.1) (z.2 + θ z.1)

/-- Time-normalized Hamilton vector field. -/
def normalized (p : Ray.Phase 4 → ℝ) (z : Ray.Phase 4) : Ray.Phase 4 :=
  let H := Ray.hamil p z
  (H.1 0)⁻¹ • H

/-- Fixed data for the two tests. -/
structure Game (α : Type) where
  K : Scale
  c : ℋ (Carrier α)
  g : ℋ (X 4 → Mat 4)
  Ω : ℋ (Set (X 4))
  /-- Coarse frequency cap under consideration, before allowing a little slack. -/
  M : ℝ

namespace Game

variable (G : Game α)

def cap : Test → ℝ
  | .coarse => G.M
  | .fine => 0.92

def Good (mode : Test) (z : Node α) : Prop :=
  match mode with
  | .coarse =>
    ∃ q : ℋ α, G.K.Allowed G.c q z.x ∧ G.K.Bd 0.92 (z.ξ - G.c.grad q z.x)
  | .fine => G.K.Bd 0.05 z.ξ

variable (mode : Test)

/-- Instantaneous move between nodes (possibly noncharacteristic).
Fine kick imposes no relation between the charges. -/
structure Kick (z y : Node α) : Prop where
  dx : G.K.Bd (-mode.d) (y.x - z.x)
  dξ : match mode with
    | .coarse =>
      ∃ q : ℋ α, G.K.Allowed G.c q z.x ∧
        G.K.g.Dom (y.ξ - z.ξ - G.c.grad q z.x)
          (G.K.val ^ (-0.2999 : ℝ) * max G.K.val ‖z.ξ‖)
    | .fine =>
      G.K.g.Dom (y.ξ - z.ξ) (G.K.val ^ (-0.01 : ℝ) * ‖z.ξ‖)

/-- Nodes permitted on a free leg. -/
structure Admissible (z : Node α) : Prop where
  label : mode = .coarse → Ev (z.q = G.c.lf)
  inside : Ev (z.x ∈ G.Ω)
  allowed : G.K.Allowed G.c z.q z.x
  lo : G.K.Lo (mode.target - 0.001) z.ξ
  hi : G.K.Bd (G.cap mode + 0.001) z.ξ

/-- Approximate ODE control. -/
structure Controls {n : ℕ} (t : ℋ ℝ)
    (x ξ : ℋ (ℝ → X n)) (v : ℋ (Ray.Phase n)) : Prop where
  c_x : Ev (CAt 1 x t)
  c_ξ : Ev (CAt 1 ξ t)
  vel : G.K.Bd (-mode.d) (deriv x t - v.1)
  freq : G.K.g.Dom (deriv ξ t - v.2) (G.K.val ^ (-mode.d) * ‖ξ t‖)

/-- Conditions on a characteristic leg, pointwise in time.
Control given on residual and full frequencies; we include convenience properties
for the future spatial curve as well. -/
structure FreeAt (L : Leg α) (t : ℋ ℝ) : Prop where
  ok : G.Admissible mode (L.node t)
  time : Ev (L.x t 0 = t)
  null : Ev ((G.g (L.x t)).inv.bil (L.full G.c t) (L.full G.c t) = 0)
  ne : Ev ((L.future G.c t).2 ≠ 0)
  cov : Ev (L.sign • L.full G.c t =
    Ray.cov (G.g (L.x t)) 0 (L.future G.c t).2)
  residual : G.Controls mode t L.x L.ξ
    (normalized (qwave G.g (G.c.grad L.q)) (L.x t, L.ξ t))
  full : G.Controls mode t L.x (L.full G.c)
    (normalized (qwave G.g 0) (L.x t, L.full G.c t))
  spatial : G.Controls mode t (fun s => (L.future G.c s).1) (fun s => (L.future G.c s).2)
    (Ray.rhs G.g 0 t (L.future G.c t))

/-- Free leg, i.e., the approximate propagation relation used in the path criterion. -/
structure Free (L : Leg α) : Prop where
  sign : L.sign = 1 ∨ L.sign = -1
  le : Ev (L.a ≤ L.b)
  length : ordinary.Dom (L.b - L.a) (Real.log G.K.val)
  valid (t : ℋ ℝ) (_ : Ev (t ∈ Set.Icc L.a L.b)) : G.FreeAt mode L t

structure Bad (L : Leg α) : Prop extends G.Free mode L where
  bad (t : ℋ ℝ) (_ : Ev (t ∈ Set.Icc L.a L.b)) : ¬ G.Good mode (L.node t)

/-- An arrow from one bad leg to another. -/
structure Edge (L R : Leg α) : Prop where
  left : G.Bad mode L
  right : G.Bad mode R
  kick : G.Kick mode L.stop R.start

/-- Path criterion hypotheses for one test. -/
structure PathCriterion : Prop where
  forward (L : Leg α) (_ : G.Free mode L) : G.Good mode L.start → G.Good mode L.stop
  short : ∃ h : ℝ, 0 < h ∧ ∀ L : Leg α, G.Free mode L →
    Ev (L.b - L.a ≤ h * Real.log G.K.val) →
    G.K.g.Dom L.start.ξ (G.K.val ^ (0.0000001 : ℝ) * ‖L.stop.ξ‖) ∧
    G.K.g.Dom L.stop.ξ (G.K.val ^ (0.0000001 : ℝ) * ‖L.start.ξ‖)
  bounded : ∃ H : ℝ, ∀ L R : Leg α,
    G.Bad mode L → Relation.ReflTransGen (G.Edge mode) L R →
      Ev (R.b - L.a ≤ H * Real.log G.K.val)

end Game

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

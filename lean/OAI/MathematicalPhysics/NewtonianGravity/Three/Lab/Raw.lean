module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Trail
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Knobs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
open Two Final Filter Metric NC

/-- Dyadic scale raised to the given exponent. -/
abbrev size (n : ℕ) (p : ℝ) : ℝ := (2 ^ n : ℝ) ^ p

/-- NC prediction (size index same as that supplied to the program).
Only require NC inputs here; substitution + local Lipschitz allows
operation at positive rates on buffered domains. -/
def Parallel {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
    (s : ℕ → Set X) (f : ℕ → X → Y) : Prop :=
  ∀ {ι : Type} {C : Ctx ι} {x}, Tendsto C.n C.l atTop →
    RunsR .nc C x → (∀ᶠ i in C.l, x i ∈ s (C.n i)) →
      RunsR .nc C (fun i => f (C.n i) (x i))

/-- Work level self-map, with forward and backward domains.
We need not require that the two domains are exact images of each other. -/
structure Link (d : ℕ) where
  iso : ℕ → Arr d
  dom : Bool → ℕ → Set (Loc d)

variable {d : ℕ}

/-- Read a map forward or backward. -/
def orient (fwd : Bool) (a : Arr d) : Arr d := bif fwd then a else a⁻¹

def Link.act (a : Link d) (fwd : Bool) (n : ℕ) : Arr d :=
  orient fwd (a.iso n)

/-- Intrinsic estimates on a slot (both directions).
`h` is an exponent allowed for growth and inverse radii. -/
structure Link.Bounds (a : Link d) (g : ℕ → Prim d) (h : ℝ) (n : ℕ) : Prop where
  small : ∀ f, ∀ x ∈ a.dom f n, ‖x‖ ≤ size n h
  control : ∀ f, ∀ x ∈ a.dom f n,
    CE.Controlled (g n) (a.act f n) id x (size n (-h)) (size n h)

def Link.Predict (a : Link d) (g : ℕ → Prim d) : Prop :=
  ∀ f, Parallel (a.dom f) (fun n => CE.readout (g n) (a.act f n))

/-- Crossed parameters: both wide positions (absolute W coordinates),
sending first. -/
abbrev Cross (d : ℕ) := Param × PC d

/-- A call supporting transmission from one port to another. -/
structure Raw (d : ℕ) where
  link : Link d
  /-- Narrow momenta as functions of crossed parameters. -/
  narrow : ℕ → Cross d → PC d

def pick (fwd : Bool) (v : PC d) : Rn d := bif fwd then v.1 else v.2

namespace Raw
variable (a : Raw d)

/-- Matched point on the sending or receiving side. -/
def loc (fwd : Bool) (n : ℕ) (z : Cross d) : Loc d :=
  (z.1, pick fwd z.2, pick fwd (a.narrow n z))

/-- Change of level longitude as a function of crossed parameters. -/
def yaw (g : ℕ → Prim d) (n : ℕ) (z : Cross d) : ℝ :=
  (a.link.iso n).yaw (g n) (a.loc true n z)

/-- Change of clock as a function of crossed parameters. -/
def clock (g : ℕ → Prim d) (n : ℕ) (z : Cross d) : ℝ :=
  (a.link.iso n).clock (g n) (a.loc true n z)

structure Bounds (g : ℕ → Prim d) (b h : ℝ) (s : Set (Cross d)) (n : ℕ) : Prop where
  link : a.link.Bounds g h n
  match_eq : ∀ z ∈ s, (a.link.iso n).eval (a.loc true n z) = a.loc false n z
  reaches : ∀ f, ∀ z ∈ s,
    closedBall (a.loc f n z) (size n (-h)) ⊆ a.link.dom f n
  narrow : ∀ z ∈ s, ABound (size n (-h)) (a.narrow n) z (size n (-b / 2))
  yaw : ∀ z ∈ s, ABound (size n (-h)) (a.yaw g n) z (size n h)

structure Predict (g : ℕ → Prim d) (s : Set (Cross d)) : Prop where
  link : a.link.Predict g
  narrow : Parallel (fun _ => s) a.narrow

end Raw

/-- Compact slots pay losses at most `compact k`, parabolic ones `para k`. -/
abbrev compact (k : Knobs) : ℝ := k.lo 40000

abbrev para (k : Knobs) : ℝ := k.lo 30500

end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

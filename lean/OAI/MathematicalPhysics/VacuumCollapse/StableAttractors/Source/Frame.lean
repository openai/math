module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Basics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHTape

/-!
# Frame slots [V] F1; strong alignment ESlow

Definitions. We use strong alignment throughout, with a graph polynomial
of degree N+1 (the extra layer is stable). Coordinates about `focus` in
both charts. We encode polynomials by derivatives, not divided by factorials.

Main pointers: `PoseAPI` (chart properties and the action isomorphism),
`Motion` (velocity and infinitesimal formulas), `CanonicalAPI` (periodic frame).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Filter Topology

/-- Angular multiindex of degree ≤ n. -/
@[ext] structure AM (n : ℕ) where
  l : ℕ
  r : ℕ
  bound : l + r ≤ n
deriving DecidableEq

namespace AM

variable {n : ℕ}

instance : Fintype (AM n) :=
  let f (a : AM n) : Fin (n+1) × Fin (n+1) :=
    (⟨a.l, by have := a.bound; omega⟩, ⟨a.r, by have := a.bound; omega⟩)
  Fintype.ofInjective f (fun _ _ e => AM.ext
    (congrArg (fun p => (p.1 : ℕ)) e)
    (congrArg (fun p => (p.2 : ℕ)) e))

instance : Zero (AM n) := ⟨⟨0, 0, Nat.zero_le _⟩⟩

def deg (a : AM n) : ℕ := a.l + a.r

def list (a : AM n) : List (Fin 2) :=
  List.replicate a.l 0 ++ List.replicate a.r 1

def dot (a : AM n) (b : X 2) : ℝ := a.l * b 0 + a.r * b 1

/-- Encode an angular derivative word by multiplicities. -/
def counts (w : TapeIdx (Fin 2) n) : AM n where
  l := w.val.count 0
  r := w.val.count 1
  bound := by
    refine le_trans ?_ w.property
    induction w.val with
    | nil => exact le_rfl
    | cons i _ ih =>
      rw [List.count_cons, List.count_cons, List.length_cons]
      fin_cases i <;> simp <;> omega

/-- Reconstruct the polynomial with given derivatives at zero. -/
def eval (a : AM n → ℝ) : X 2 → ℝ := Tape.eval (fun w => a (counts w))

end AM

/-- Coordinates of spatial frames; also the matching derivatives of h. -/
inductive Key (c : Config)
  | vert
  | pure (a : AM (c.N + 1))
  | angular (i : Fin 2) (a : AM c.N)
deriving DecidableEq, Fintype

/-- Spatial frame parameters, excluding spin. -/
abbrev Pose (c : Config) := Key c → ℝ

/-- Spatial pose and angle (relative to the Eulerian Gram–Schmidt screen). -/
abbrev Frame (c : Config) := Pose c × ℝ

variable {c : Config}

namespace Key

/-- Diagonal exponent in the linearized frame dynamics. -/
def rate (v : Rates) : Key c → ℝ
  | vert => 0
  | pure a => v.κ - a.dot v.b
  | angular i a => v.b i - a.dot v.b

/-- Common weight ≤ 1 (ordinary alignment). -/
def low : Key c → Bool
  | vert => true
  | pure a => a.deg ≤ c.N
  | angular _ a => a.deg ≤ 1

end Key

abbrev LowKey (c : Config) := {k : Key c // k.low}
abbrev Low (c : Config) := (LowKey c → ℝ) × ℝ

def project (z : Frame c) : Low c := (fun i => z.1 i, z.2)
def injectLow (z : Low c) : Frame c := (fun i => if h : i.low then z.1 ⟨i, h⟩ else 0, z.2)

namespace Pose

def slope (z : Pose c) : ℝ := z .vert
def graph (z : Pose c) : X 2 → ℝ := AM.eval fun a => z (.pure a)
def angular (z : Pose c) (θ : X 2) : X 2 :=
  fun i => AM.eval (fun a => z (.angular i a)) θ
def axes (z : Pose c) : Mat 2 := jac z.angular 0

/-- Triangular model for the aligned-to-Eulerian chart near the focus. -/
def model (z : Pose c) (x : X 3) : X 3 :=
  let y := x - focus
  let f := z.angular (X.tail y)
  here (z.slope * y 0 + z.graph (f - z.angular 0)) f

/-- Open admissible set. -/
structure Valid (z : Pose c) : Prop where
  near : ‖z.model focus - focus‖ < 0.011
  pos : 0 < z.slope
  axes : ∀ (i j : Fin 2), j ≠ i → |z.axes j i| < 0.2 * z.axes i i

/-- Requirements on the chosen family of charts. -/
structure Extension (F : Pose c → X 3 → X 3) : Prop where
  model : ∀ z, z.Valid → ∀ᶠ q in 𝓝 (z, focus), F q.1 q.2 = q.1.model q.2
  smooth : ∀ z, z.Valid → ∀ x, CAt ⊤ (Function.uncurry F) (z, x)
  nonsingular : ∀ z, z.Valid → ∀ x, (jac (F z) x).det ≠ 0
  bijective : ∀ z, z.Valid → Function.Bijective (F z)
  support : ∀ z, z.Valid → ∀ x, 0.04 ≤ ‖x - focus‖ → F z x = x
  outside : ∀ z, z.Valid → ∀ x, 0.03 ≤ |(x - focus) 0| → F z x 0 = x 0
  vertical : ∀ z, z.Valid → ∀ x, |(x - focus) 0| < 0.03 →
    0 < pd 0 (F z) x 0 ∧ X.tail (pd 0 (F z) x) = 0

/-- Chosen chart, aligned to Eulerian. -/
def fwd : Pose c → X 3 → X 3 := Classical.epsilon Extension

/-- Inverse chart, Eulerian to aligned. -/
def back (z : Pose c) : X 3 → X 3 := Function.invFun z.fwd

def center (z : Pose c) : X 3 := z.fwd focus
def event (z : Pose c) (t : ℝ) : X 4 := X.cons t z.center

/-- Cotangent action to Eulerian phase space. -/
def cot (z : Pose c) (u : Ray.Phase 3) : Ray.Phase 3 :=
  (z.fwd u.1, (jac z.fwd u.1).inv.tp.mv u.2)

/-- Chart velocity for pose velocity w. -/
def dt (z w : Pose c) (x : X 3) : X 3 :=
  fderiv ℝ (fun z' => fwd z' x) z w

/-- Infinitesimal precomposition. -/
def field (z w : Pose c) (x : X 3) : X 3 :=
  (jac z.fwd x).inv.mv (z.dt w x)

end Pose

/-- Time-dependent chart. -/
def chart (z : ℝ → Pose c) (x : X 4) : X 4 :=
  X.cons (x 0) ((z (x 0)).fwd (X.tail x))

def unchart (z : ℝ → Pose c) (x : X 4) : X 4 :=
  X.cons (x 0) ((z (x 0)).back (X.tail x))

/-- Contact variables: aligned position and momentum ratio p. -/
abbrev Stage := X 3 × X 2

def pole : Stage := (focus, 0)

def lift (u : Stage) : Ray.Phase 3 := (u.1, -X.cons 1 u.2)

def fiber (Y : X 3 → X 3) (u : Stage) : ℝ :=
  X.cons 1 u.2 ⬝ᵥ Y u.1

def dilator (v : Rates) (x : X 3) : X 3 :=
  X.cons v.κ v.b * (x - focus)

/-- Extract matching derivatives. -/
def read (c : Config) (h : Stage → ℝ) : Pose c
  | .vert => pd (.inl 0) h pole
  | .pure a => pds a.list (fun θ => h (here 0 θ, 0)) 0
  | .angular i a => pds a.list (fun θ => pd (.inr i) h (here 0 θ, 0)) 0

/-- Extract matching Hamiltonian derivatives and central spin. -/
def extract (c : Config) (h σ : Stage → ℝ) : Frame c := (read c h, σ pole)

/-- Reconstruction of matching derivatives. -/
def write (z : Pose c) : Stage → ℝ :=
  fiber fun x =>
    let y := x - focus
    X.cons (z.slope * y 0 + z.graph (X.tail y)) (z.angular (X.tail y))

/-- Rate target on matching derivatives. -/
def target (c : Config) (v : Rates) : Frame c := (read c (fiber (dilator v)), v.ω)

namespace Pose

def ray (z : Pose c) : Ray.Phase 3 := z.cot (lift pole)

/-- `h = H/q_v` in the moving chart, at chart velocity corresponding to w. -/
def h (z w : Pose c) (g : X 3 → Mat 4) (u : Stage) : ℝ :=
  let a := z.cot (lift u);
  -Ray.ham (g a.1) 0 a.2 - fiber (z.field w) u

/-- Infinitesimal precomposition on matching derivatives; invertible in w at valid poses. -/
def action (z w : Pose c) : Pose c := read c (fiber (z.field w))

def unaction (z : Pose c) : Pose c → Pose c := Function.invFun z.action

end Pose

namespace Frame

abbrev Valid (z : Frame c) := z.1.Valid

def h (z w : Frame c) (g : GField) (t : ℝ) : Stage → ℝ :=
  z.1.h w.1 (fun x => g (X.cons t x))

def spin (z w : Frame c) (g : GField) (t : ℝ) (u : Stage) : ℝ :=
  Cyl.spin g t (z.1.cot (lift u)) - w.2

/-- Alignment error on matching derivatives and central spin. -/
def error (z w : Frame c) (g : GField) (v : Rates) (t : ℝ) : Frame c :=
  extract c (z.h w g t) (z.spin w g t) - target c v

def action (z w : Frame c) : Frame c := (z.1.action w.1, w.2)
def unaction (z w : Frame c) : Frame c := (z.1.unaction w.1, w.2)

end Frame

/-- ODE for the pose. Metric on a slice (all components). -/
def poseVel (g : X 3 → Mat 4) (v : Rates) (z : Pose c) : Pose c :=
  z.unaction (read c (z.h 0 g) - (target c v).1)

/-- ODE for all frame slots. Metric in Eulerian coordinates. -/
def frameVel (g : GField) (v : Rates) (t : ℝ) (z : Frame c) : Frame c :=
  (poseVel (fun x => g (X.cons t x)) v z.1, Cyl.spin g t z.1.ray - v.ω)

/-- The pure angular tangent in aligned phase space, mapped to Eulerian. -/
def Pose.rayTangent (z : Pose c) (i : Fin 2) : Ray.Phase 3 :=
  pd (.inl i.succ) z.cot (lift pole)

/-- Compatibility of a (not necessarily normalized) frame with a mark.
The radial component in the lifted slow vector is left implicit. -/
structure Tracks (m : Mark) (z : ℝ → Frame c) : Prop where
  ray : ∀ t, m.z t = Ray.dil (z 0).1.slope (z t).1.ray
  slow : ∀ i t, ∃ r : ℝ, (z 0).1.axes i i • m.slow i t =
    Ray.dil (z 0).1.slope ((z t).1.rayTangent i) + (0, r • (m.z t).2)
  angle : ∀ t, m.angle t = (z t).2 - (z 0).2

/-- Normalization quantities. -/
def Frame.pin (z : Frame c) : X 4 :=
  ![z.1.slope, z.1.axes 0 0, z.1.axes 1 1, z.2]

/-- Normalized frame. -/
structure Normal (g : GField) (L : ℝ) (m : Mark) (z : ℝ → Frame c) : Prop where
  periodic : Function.Periodic z L
  valid : ∀ t, (z t).Valid
  deriv : ∀ t, HasDerivAt z (frameVel g m.v t (z t)) t
  tracks : Tracks m z
  pin : (z 0).pin = ![1, 1, 1, 0]

/-- Canonical periodic frame. -/
def canonical (c : Config) (g : GField) (L : ℝ) (m : Mark) : ℝ → Frame c :=
  Classical.epsilon (Normal g L m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

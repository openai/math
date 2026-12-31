module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryStress
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Killing symmetries of AdS: boosts and their boundary action

`ChargeVec` coordinates identify the AdS isometry algebra with its dual
by a Euclidean pairing. Its conformal action on the wall `cyl` is `ckv`.
We give finite conformal transformations, lifted to the real-time cover.
In particular these include boosts, used for change of marking.

Sign: our infinitesimal fields are derivatives of a left action;
our algebra bracket is the **negative** of vector field bracket.

See `API` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV

set_option autoImplicit false
@[expose] public section
noncomputable section

open ChargeVec
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-- Algebra parameter space. -/
abbrev alg := line ×ᵐ (flat 3 ×ᵐ (flat 3 ×ᵐ flat 3))

/-- Signature −−+++. Last three coordinates. -/
def space (v : V 5) : V 3 := sp (sp v)

def lift (t : ℝ) (n : V 3) : V 5 := tx (Real.cos t) (tx (Real.sin t) n)

def infAct (x : ChargeVec) (w : V 5) : V 5 :=
  let (a,b,u,v) := x
  tx (-a * w 1 + u ⬝ᵥ space w)
    (tx (a * w 0 + v ⬝ᵥ space w) (crossProduct b (space w) + w 0 • u + w 1 • v))

/-- Generator. -/
def gen (x : ChargeVec) : Mat 5 5 := Matrix.of fun i j => infAct x (Pi.single j 1) i

def read (A : Mat 5 5) : ChargeVec :=
  (A 1 0, ![A 4 3, A 2 4, A 3 2], space (A.col 0), space (A.col 1))

def bracket (x y : ChargeVec) : ChargeVec :=
  let (a,b,u,v) := x
  let (c,d,w,z) := y
  (v ⬝ᵥ w - z ⬝ᵥ u, crossProduct b d - crossProduct u w - crossProduct v z,
    crossProduct b w - crossProduct d u + c • v - a • z,
    crossProduct b z - crossProduct d v - c • u + a • w)

def mat (x : ChargeVec) := NormedSpace.exp (gen x)

/-- Adjoint action of exp x. -/
def drag (x y : ChargeVec) := read (mat x * gen y * mat (-x))

/-- Cartan involution. -/
def theta (x : ChargeVec) : ChargeVec :=
  (x.1, x.2.1, -x.2.2.1, -x.2.2.2)

/-- Coadjoint action of exp x (push-forward of charges). -/
def act (x Q : ChargeVec) := drag (theta x) Q

def normFactor (v : V 5) := (Real.sqrt (v 0 ^ 2 + v 1 ^ 2))⁻¹

def normalize (v : V 5) := normFactor v • v

def angle (x : ChargeVec) (t : ℝ) (n : V 3) : ℝ :=
  let a := Classical.epsilon (fun a : ℝ → ℝ =>
    a 0 = t ∧ Continuous a ∧ ∀ s,
      let v := normalize (mat (s • x) *ᵥ lift t n)
      Real.cos (a s) = v 0 ∧ Real.sin (a s) = v 1)
  a 1

def weight (x : ChargeVec) (q : cyl) : ℝ := normFactor (mat x *ᵥ lift q.1 q.2.1)

/-- Time-one action on the marked cylinder. -/
def flow (x : ChargeVec) (q : cyl) : cyl :=
  let n := space (normalize (mat x *ᵥ lift q.1 q.2.1))
  (angle x q.1 q.2.1, if h : n ⬝ᵥ n = 1 then ⟨n, h⟩ else q.2)

/-- Infinitesimal conformal factor on the marked cylinder. -/
def factor (x : ChargeVec) (q : cyl) : ℝ :=
  -(x.coeff q.1 ⬝ᵥ q.2.1)

section CK
variable {m : ℕ}

/-- Coordinate vector field. -/
def vector (M : Mfd m) (e : OpenPartialHomeomorph M (V m)) (X : M → V m) (y : V m) :=
  jac M (flat m) e (e.symm y) *ᵥ X (e.symm y)

/-- Lie derivative of the metric in coordinates. -/
def lie (g : V m → Mat m m) (X : V m → V m) (y : V m) :=
  fderiv ℝ g y (X y) + (jacmat X y)ᵀ * g y + g y * jacmat X y

/-- Conformal Killing vector field with specified infinitesimal conformal factor. -/
def IsCK (M : Mfd m) (g : M → Mat m m) (X : M → V m) (w : M → ℝ) : Prop :=
  ∀ {e}, IsChart M ∞ e → ∀ y ∈ e.target,
    ContDiffAt ℝ ∞ (vector M e X) y ∧
    lie (M.inChart g e) (vector M e X) y = (2 * w (e.symm y)) • M.inChart g e y
end CK

class API : Prop where
  gen_mulVec (x v) : gen x *ᵥ v = infAct x v
  gen_bracket (x y) : gen (bracket x y) = gen x * gen y - gen y * gen x
  gen_drag (x y) : gen (drag x y) = mat x * gen y * mat (-x)
  contDiff_drag : ContDiff ℝ ∞ (Function.uncurry drag)
  drag_zero (y) : drag 0 y = y
  drag_add (x y) (s t : ℝ) :
    drag ((s + t) • x) y = drag (s • x) (drag (t • x) y)
  hasDerivAt_drag (x y) : HasDerivAt (fun s : ℝ => drag (s • x) y) (bracket x y) 0
  pair_act (x y Q) : pair y (act x Q) = pair (drag (-x) y) Q
  linear_act (x) : IsLinearMap ℝ (act x)
  contDiff_act : ContDiff ℝ ∞ (Function.uncurry act)
  act_zero (Q) : act 0 Q = Q
  hasDerivAt_act (x Q) :
    HasDerivAt (fun s : ℝ => act (s • x) Q) (bracket (theta x) Q) 0
  cd_flow : Cd (alg ×ᵐ cyl) cyl ∞ (Function.uncurry flow)
  cd_weight : Cd (alg ×ᵐ cyl) line ∞ (Function.uncurry weight)
  flow_zero (q) : flow 0 q = q
  weight_zero (q) : weight 0 q = 1
  flow_add (x q) (s t : ℝ) :
    flow ((s + t) • x) q = flow (s • x) (flow (t • x) q)
  weight_add (x q) (s t : ℝ) :
    weight ((s + t) • x) q = weight (s • x) (flow (t • x) q) * weight (t • x) q
  flow_neg_flow (x q) : flow (-x) (flow x q) = q
  flow_period (x q) :
    flow x (cylShift (2 * Real.pi) q) = cylShift (2 * Real.pi) (flow x q)
  weight_period (x q) : weight x (cylShift (2 * Real.pi) q) = weight x q
  warp (x) : IsWarp (flow x) (weight x)
  flow_ckv (x y q) :
    jac cyl cyl (flow x) q *ᵥ ckv y q = ckv (drag x y) (flow x q)
  vel_flow (x q t) :
    vel cyl (fun s : ℝ => flow (s • x) q) t = ckv x (flow (t • x) q)
  hasDerivAt_weight (x q t) :
    HasDerivAt (fun s : ℝ => weight (s • x) q)
      (factor x (flow (t • x) q) * weight (t • x) q) t
  isCK_ckv (x) : IsCK cyl cylMetric (ckv x) (factor x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV

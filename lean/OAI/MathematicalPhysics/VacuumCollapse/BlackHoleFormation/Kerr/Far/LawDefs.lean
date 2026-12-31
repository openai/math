module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread.Thread

/-!
# The far-field system

The coefficients are smooth functions of a `Slot` containing independent variables
`(n, (x, p), a)`, respectively sphere direction, boundary defining function, modulation
parameter, and connection perturbation data. We need not only their vanishing properties at
the base points, but smooth factorizations, which make conormal estimates much simpler.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false

open Set
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

noncomputable section

variable {P A Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

@[expose] public section
open SmoothBranching

def FactorsOn {X Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (s : Set X) (g : X → Y) (f : X → Z) : Prop :=
  ∃ h : X → Z →L[ℝ] Y, ContDiff ℝ ∞ h ∧ ∀ x ∈ s, g x = h x (f x)

abbrev Slot (P A : Type) := V 3 × (ℝ × P) × A

def Slot.domain : Set (Slot P A) := {u | rad u.1 = 1}

/-- A conormal system for a pair of fields:

* a wave-like unknown in W (Weyl),
* transport variables in A (connection),

with modulation parameter in P. See `Law.EqAt` below for the equations. All coefficients
are given with smooth extensions, globally; they only need to represent the geometric
quantities in a small neighborhood of the background and near infinity. -/
structure Law (P W A : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup A] [NormedSpace ℝ A] where
  shape : Shape W
  /-- Connection variables needed in coefficients. -/
  drop : End A
  /-- Subset of those variables, for which stronger estimates will be needed. -/
  split : V 3 → End A
  /-- Coefficient corrections (relative to the Shape). -/
  K : Option Axis → Slot P A → End W
  /-- Weyl coupling in connection transport. -/
  R : Slot P A → W →L[ℝ] A
  /-- Source for Weyl. -/
  f : Slot P A → (A × P) →L[ℝ] W
  /-- Source for connection. -/
  h : (V 3 × ℝ × P) → (A × P) →L[ℝ] A
  cdSplit : ContDiff ℝ ∞ split
  cdK (i) : ContDiff ℝ ∞ (K i)
  cdR : ContDiff ℝ ∞ R
  cdf : ContDiff ℝ ∞ f
  cdh : ContDiff ℝ ∞ h

namespace Law

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (s : Law P W A)

def PP (i : Option Axis) (u : Slot P A) : End W :=
  (s.shape.P u.1).comp ((s.K i u).comp (s.shape.P u.1))

structure Good : Prop where
  shape : s.shape.Good
  drop_drop (a) : s.drop (s.drop a) = s.drop a
  split_drop (n a) : s.split n (s.drop a) = s.split n a
  split_split {n} (hn : rad n = 1) (a) : s.split n (s.split n a) = s.split n a
  symK (i u) : s.shape.Sym (s.K (some i) u)
  factorK (i) : FactorsOn Slot.domain (s.K i) Prod.snd
  /-- The characteristic-to-characteristic coefficients have improved vanishing.
  Moreover their dependence on the connection factors through split. -/
  factorPP (i) : FactorsOn Slot.domain (s.PP i)
    (fun u => (u.2.1.1 • u.2.1, u.2.2))
  splitPP (i) {u : Slot P A} (hu : rad u.1 = 1) :
    s.PP i u = s.PP i (u.1, u.2.1, s.split u.1 u.2.2)
  factorRP : FactorsOn Slot.domain (fun u => (s.R u).comp (s.shape.P u.1))
    (fun u => u.2.1.1)
  factorSR : FactorsOn Slot.domain (fun u => (s.split u.1).comp (s.R u))
    (fun u => u.2.1.1)
  /-- The stronger variables don't see the borderline Weyl component. -/
  SRP {u : Slot P A} (hu : rad u.1 = 1) (w : W) :
    s.split u.1 (s.R u (s.shape.P u.1 w)) = 0

/-- PDE system at a point, with parameter `p` and modulation speed `pdot`. -/
def EqAt (z : V 4) (p pdot : P) (u : V 4 → W) (a : V 4 → A) : Prop :=
  let v : Slot P A := (ang z, (x z, p), s.drop (a z))
  s.shape.L z (fun i => s.K i v) u = s.f v (s.drop (a z), pdot) ∧
  fderiv ℝ a z (Thread.X z) = s.h (ang z, x z, p) (a z, pdot) + s.R v (u z)

end Law
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

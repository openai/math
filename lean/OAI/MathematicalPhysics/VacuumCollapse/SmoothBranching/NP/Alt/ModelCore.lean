module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Tail

/-!
# Spatial-end leading model: common interfaces

In the upgrade of the incoming radiation realization to model asymptotics
(cf. Iq1.1, CLK N), match the divided Weyl field to a homogeneous model.
The cone curvature slots visible from charges match to good order.

* `Rose`: angular correspondence of the cone framing.
* `Charge`: angular observables.
* `Etched`: the visible slots match.
* `Blueprint`: homogeneous model of divided Weyl, corresponding
  to pure mass and angular TT models after a Lorentz transformation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open News Ultra

/-! ## Sphere conventions -/

/-- Round projector. -/
def proj (n : V 3) : Mat 3 3 := q (tx 0 n)

/-- Angular derivative (sphere in ℝ³). -/
def da3 {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (i : Fin 3) (f : V 3 → F) (n : V 3) : F :=
  fderiv ℝ f n ((proj n).col i)

/-- Round divergence for a tangent trace-free two-tensor;
also used on angular skew tensors. -/
def divQ (A : V 3 → Mat 3 3) (n : V 3) : V 3 :=
  fun i => ∑ j, da3 j A n j i

/-- Angular curl as skew tensor. -/
def curlQ (v : V 3 → V 3) (n : V 3) : Mat 3 3 :=
  Matrix.of fun i j =>
    (da3 i v n j + n j * v n i) - (da3 j v n i + n i * v n j)

def dd (A : V 3 → Mat 3 3) (n : V 3) : ℝ :=
  ∑ i, da3 i (divQ A) n i

/-! ## Labelled cone -/

/-- Leading cut in coordinates; n is a point of the marked sky.
N is the complementary null vector. -/
structure Rose where
  U : V 3 → V 4
  N : V 3 → V 4

def Rose.e (o : Rose) (n : V 3) (i : Fin 3) : V 4 :=
  da3 i o.U n

/-- Round frame at a sky point. -/
structure Rose.At (o : Rose) (n : V 3) : Prop where
  past : o.U n 0 < 0
  uu : bil (eta 4) (o.U n) (o.U n) = 0
  ue (i) : bil (eta 4) (o.U n) (o.e n i) = 0
  un : bil (eta 4) (o.U n) (o.N n) = 1
  ee (i j) : bil (eta 4) (o.e n i) (o.e n j) = proj n i j
  en (i) : bil (eta 4) (o.e n i) (o.N n) = 0
  nn : bil (eta 4) (o.N n) (o.N n) = 0

structure Rose.Valid (o : Rose) : Prop where
  frame : ∀ n ∈ sky, o.At n
  cd : ∀ n ∈ sky, ContDiffAt ℝ ∞ o.U n
  cdN : ∀ n ∈ sky, ContDiffAt ℝ ∞ o.N n
  angle : SkyDiffeo (fun n => dir (sp (o.U n)))

/-- Mass and magnetic readings in marked directions (normalization
gives twice mass for standard positive Schwarzschild). -/
structure Charge where
  C : V 3 → ℝ
  M : V 3 → Mat 3 3

/-- Regularity and compatibility needed from charges to build a model. -/
structure Charge.Valid (c : Charge) : Prop where
  cd : ∀ n ∈ sky, ContDiffAt ℝ ∞ c.C n
  cdM : ∀ n ∈ sky, ContDiffAt ℝ ∞ c.M n
  curl : ∃ S, Plane.TT ∞ S ∧ ∀ n ∈ sky, c.M n = -curlQ (divQ S) n

def Charge.Static (c : Charge) (o : Rose) (m : ℝ) : Prop :=
  ∀ n ∈ sky, c.C n = 2 * m / rad (sp (o.U n)) ^ 3 ∧ c.M n = 0

/-! ## Divided Weyl asymptotics -/

/-- The slots for cone flux. -/
abbrev Ink := Mat 3 3 × V 3 × ℝ × Mat 3 3 × V 3

def printSlots (L N : V 4) (e : Fin 3 → V 4) (A : T4 4) : Ink :=
  (Matrix.of fun i j => eval4 A L (e i) L (e j),
   fun i => eval4 A L N L (e i),
   eval4 A L N L N,
   Matrix.of fun i j => eval4 A L N (e i) (e j),
   fun i => eval4 A L N N (e i))

def Rose.slots (o : Rose) (n : V 3) (A : T4 4) : Ink :=
  printSlots (o.U n) (o.N n) (o.e n) A

def Charge.palette (c : Charge) (n : V 3) : Ink :=
  (0, 0, -c.C n, -c.M n, fun i => -(da3 i c.C n + divQ c.M n i) / 2)

/-- Cone slot asymptotics in the spatial-end chamber.
D is the all-down divided Weyl tensor in unzoomed coordinates.
No bound required here on purely radiation slots. -/
def Etched (o : Rose) (c : Charge) (D : V 4 → T4 4) : Prop :=
  ∀ (d : Hy ℝ) (n : Hy (V 3)), Ev (0 < d) → d ≺ 1 → Ev (n ∈ sky) →
    ‖o.slots n (d ^ 3 • D (d • o.U n)) - c.palette n‖ ≲ d ^ (0.615 : ℝ)

structure Weyl (g : Mat 4 4) (D : T4 4) : Prop where
  skew_left (i j k l) : D i j k l = -D j i k l
  skew_right (i j k l) : D i j k l = -D i j l k
  swap (i j k l) : D i j k l = D k l i j
  bianchi (i j k l) : D i j k l + D i k l j + D i l j k = 0
  trace (j l) : ∑ i, ∑ k, g⁻¹ i k * D i j k l = 0

structure MaxwellAt (g : V 4 → Mat 4 4) (D : V 4 → T4 4) (y : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ D y
  weyl : Weyl (g y) (D y)
  div (j k l) : ∑ a, ∑ i, (g y)⁻¹ a i * Coord.nabla4 g D y a i j k l = 0
  curl (a i j k l) :
    Coord.nabla4 g D y a i j k l + Coord.nabla4 g D y i j a k l +
      Coord.nabla4 g D y j a i k l = 0

/-- Linearized curvature at constant flat metric. -/
def linR (h : V 4 → Mat 4 4) (z : V 4) : T4 4 :=
  fun i j k l =>
    (pd k (pd j h) z i l + pd l (pd i h) z j k -
     pd k (pd i h) z j l - pd l (pd j h) z i k) / 2

def Q (z : V 4) : ℝ := bil (eta 4) z z / 2

/-- Inversion, allowing a Lorentz transformation:
take rest physical coordinates to original compact coordinates. -/
def invert (B : Mat 4 4) (z : V 4) : V 4 :=
  (Q z)⁻¹ • (B *ᵥ z)

/-- Leading curvature field for comparison with actual divided Weyl field. -/
structure Leading (o : Rose) (c : Charge) (D : V 4 → T4 4) : Prop where
  maxwell : ∀ y ∈ zone 1, MaxwellAt (fun _ => eta 4) D y
  homog : ∀ y ∈ zone 1, ∀ d : ℝ, 0 < d → d ^ 3 • D (d • y) = D y
  slots : ∀ n ∈ sky, o.slots n (D (o.U n)) = c.palette n

/-- Leading metric field for comparison with physical metric. -/
structure RestModel (H : V 4 → Mat 4 4) : Prop where
  cd : ∀ z, |z 0| < rad (sp z) → ContDiffAt ℝ ∞ H z
  symm : ∀ z, |z 0| < rad (sp z) → (H z).IsSymm
  homog : ∀ z, |z 0| < rad (sp z) → ∀ d : ℝ, 0 < d → d • H (d • z) = H z

/-! ## Model parameters -/

structure Blueprint where
  D : V 4 → T4 4
  B : Mat 4 4
  m : ℝ
  T : V 3 → Mat 3 3

def Blueprint.H (b : Blueprint) : V 4 → Mat 4 4 :=
  Plane.field b.m b.T

structure Blueprint.Valid (b : Blueprint) (o : Rose) (c : Charge) : Prop where
  leading : Leading o c b.D
  lorentz : pull (eta 4) b.B = eta 4
  tt : Plane.TT ∞ b.T
  rest : RestModel b.H
  curvature : ∀ z, |z 0| < rad (sp z) →
    linR b.H z = Q z • pull4 (b.D (invert b.B z)) (jacmat (invert b.B) z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

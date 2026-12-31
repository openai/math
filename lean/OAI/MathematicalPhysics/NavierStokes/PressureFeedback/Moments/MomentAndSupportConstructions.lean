module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Definition
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential


open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Moments
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Final price, a fixed power. -/
abbrev bill (B : ℝ) := B ^ (1000000000000 : ℕ)

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- Jets on `S` through the first (and optionally second) derivative in direction `e`. -/
structure Paid (dotdot : Prop) (S : Set X) (e : X) (f : X → Y) (x : X) (A : ℝ) :
    Prop where
  jet : JetBound S f x A
  dot : JetBound S (dirDerivWithin univ e f) x A
  ddot : dotdot → JetBound S (dirDerivWithin univ e (dirDerivWithin univ e f)) x A

end

structure Prices (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) : Prop where
  gt : 1 < B
  open_time : IsOpen I
  width : ∀ t ∈ I, w t ∈ Icc 0 (bill B)⁻¹

abbrev steps {X : Type} [Norm X] (r : ℝ) : Set X := {v | ‖v‖ ≤ r}

/-- Eulerian scalar/vector templates and kernels. -/
structure Priced {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (dotdot : Prop)
    (f : 𝓡 × X → Y) (A : ℝ) : Prop where
  reg : RegularOn f (I ×ˢ univ)
  paid : ∀ t ∈ I, ∀ x, Paid dotdot (steps (w t) ×ˢ steps (bill B)⁻¹) (1, 0) f (t, x) A

abbrev TX := 𝓡 × AsymptoticVector3
abbrev Profile := TX → AsymptoticVector3

def box : Set AsymptoticVector3 := {a | ∀ i, a i ∈ Icc (-1) 1}

/-- Physical buffer about a parameterized region. -/
def tube (r : ℝ) (Γ : Profile) (t : 𝓡) : Set AsymptoticVector3 :=
  {x | ∃ a ∈ box, ‖x - Γ (t, a)‖ ≤ r}

/-- A chart with time bounds through the indicated order.
Joint regularity, but only a speed bound (and time derivatives thereof)
in the parameter. -/
structure Atlas (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (dotdot : Prop)
    (Γ : Profile) : Prop where
  reg : ∃ U, IsOpen U ∧ I ×ˢ box ⊆ U ∧ RegularOn Γ U
  time : ∀ t ∈ I, ∀ a ∈ box,
    Paid dotdot (steps (w t) ×ˢ {0}) (1, 0) Γ (t, a) B
  speed : ∀ t ∈ I, ∀ a ∈ box, ∀ i,
    Paid False (steps (w t) ×ˢ {0}) (1, 0) (dirDerivWithin univ (0, asymptoticUnitVec i) Γ) (t, a) B


/-- Data for the local solver: smooth part and discrepancy bump. -/
structure GermPair where
  smooth : AsymptoticVector3 → AsymptoticVector3
  bump : AsymptoticVector3 → 𝓡

def newtonGrad (f : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) :
    AsymptoticVector3 := fun i => NearlyInternal.cPDNewton i f x

def GermPair.solve (R : GermPair) (f : AsymptoticVector3 → 𝓡)
    (y : AsymptoticVector3) : AsymptoticVector3 :=
  newtonGrad f y + spaceIntegral (fun x => f x • R.smooth (y - x))

structure GermPair.Action (B : ℝ) (R : GermPair) (f : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular (R.solve f)
  vanishes (y) : (∀ x, ‖y - x‖ ≤ B⁻¹ → f x = 0) → R.solve f y = 0
  neg_div (y) :
    -cdiv univ (R.solve f) y = f y - spaceIntegral (fun x => f x * R.bump (y - x))
  jac (y) : (jacobianWithin univ (R.solve f) y).IsSymm

structure GermPair.Good (B : ℝ) (R : GermPair) : Prop where
  reg : Regular R.smooth
  jet : ∀ x, JetBound (steps (bill B)⁻¹) R.smooth x (bill B)
  regular_bump : Regular R.bump
  jet_bump : ∀ x, JetBound (steps (bill B)⁻¹) R.bump x (bill B)
  support_bump : ∀ x, B⁻¹ < ‖x‖ → R.bump x = 0
  action : ∀ f, Regular f → BoundedSupport f → R.Action B f

/-- Data for scalar divergence solver. `(t,y,x)`: target `y`, source `x`. -/
structure ScalarKernel where
  smooth : 𝓡 × AsymptoticVector3 × AsymptoticVector3 → AsymptoticVector3

def ScalarKernel.solve (R : ScalarKernel) (t : 𝓡) (f : AsymptoticVector3 → 𝓡)
    (y : AsymptoticVector3) : AsymptoticVector3 :=
  newtonGrad f y + spaceIntegral (fun x => f x • R.smooth (t, y, x))

structure ScalarKernel.Action (B : ℝ) (Γ : Profile) (R : ScalarKernel)
    (t : 𝓡) (f : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular (R.solve t f)
  support : Function.support (R.solve t f) ⊆ tube B⁻¹ Γ t
  neg_div (y) : -cdiv univ (R.solve t f) y = f y

structure ScalarKernel.Good (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (Γ : Profile)
    (R : ScalarKernel) : Prop where
  smooth : Priced B I w False R.smooth (bill B)
  action : ∀ t ∈ I, ∀ f, Regular f →
    Function.support f ⊆ tube (B ^ 100)⁻¹ Γ t → spaceIntegral f = 0 →
    R.Action B Γ t f

/-- Data for symmetric divergence solver. -/
structure SymKernel where
  smooth : Fin 3 → 𝓡 × AsymptoticVector3 × AsymptoticVector3 → AsymptoticMatrix3

def reflect (W : AsymptoticMatrix3) : AsymptoticMatrix3 :=
  W + Wᵀ - W.trace • (1 : AsymptoticMatrix3)

def SymKernel.solve (R : SymKernel) (t : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3)
    (y : AsymptoticVector3) : AsymptoticMatrix3 :=
  reflect (Matrix.of fun i => newtonGrad (fun x => f x i) y) +
    ∑ i, spaceIntegral (fun x => f x i • R.smooth i (t, y, x))

def ZeroTorque (f : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ i j, spaceIntegral (fun x => x i * f x j - x j * f x i) = 0

structure SymKernel.Action (B : ℝ) (Γ : Profile) (R : SymKernel)
    (t : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : Regular (R.solve t f)
  support : Function.support (R.solve t f) ⊆ tube B⁻¹ Γ t
  symm (y) : (R.solve t f y).IsSymm
  neg_div (y i) : -(∑ j, dirDerivWithin univ (asymptoticUnitVec j) (R.solve t f) y i j) = f y i

structure SymKernel.Good (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (Γ : Profile)
    (R : SymKernel) : Prop where
  smooth : ∀ i, Priced B I w False (R.smooth i) (bill B)
  action : ∀ t ∈ I, ∀ f, Regular f →
    Function.support f ⊆ tube (B ^ 100)⁻¹ Γ t → spaceIntegral f = 0 → ZeroTorque f →
    R.Action B Γ t f

class CompactAPI : Prop where
  local_solver [Scale] {B : ℝ} (hb : 1 < B) : ∃ R : GermPair, R.Good B
  scalar_solver [Scale] {B I w Γ} (hp : Prices B I w) (ha : Atlas B I w False Γ) :
    ∃ R : ScalarKernel, R.Good B I w Γ
  sym_solver [Scale] {B I w Γ} (hp : Prices B I w) (ha : Atlas B I w False Γ) :
    ∃ R : SymKernel, R.Good B I w Γ

end PressureFeedback.Moments

end

end OAI.MathematicalPhysics.NavierStokes

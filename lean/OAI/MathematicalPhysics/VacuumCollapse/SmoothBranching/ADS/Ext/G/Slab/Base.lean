module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound

/-!
# The functional spaces of the passage solver

Base types and conventions for the real-variable part of the linear control argument
of the AdS manuscript (gsoft); used in the reflecting exterior construction.
We work in hole units and on a Euclidean ball, exploiting conformal factors to
identify the energy spaces. Use the following unweighting:

* Conformal factor z as below. Physical spatial metric variation = h/z,
  momentum density variation = z p; the phase variables are (h,p).
* Physical lapse and shift variation = (n/ψ, z X) where (n,X) is our smearing.
* L² integrals in Cartesian coordinates (no hidden weights). The Hilbert norms
  for phase and smearing include a zeroth order norm with weight ℓ⁻².
  Symmetric matrices are counted with all entries.

See also `Seal` (energy reduction).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Completion convention

Specify a core of tests and dot product, without changing types
(our fields are ordinary functions). Each such problem has an associated
Hilbert space. When the data do define a pre-inner product, we will have
a dense inner-product-preserving linear map to this space.
-/

structure Core (α : Type) where
  ok : α → Prop
  dot : α → α → ℝ

namespace Core

structure Model (α : Type) where
  E : Type
  [ng : NormedAddCommGroup E]
  [ip : InnerProductSpace ℝ E]
  [cs : CompleteSpace E]
  φ : α → E

attribute [instance] Model.ng Model.ip Model.cs

variable {α : Type} (c : Core α)

def Realizes (M : Model α) : Prop :=
  (∀ x, c.ok x → ∀ y, c.ok y → ⟪M.φ x, M.φ y⟫_ℝ = c.dot x y) ∧ Dense (M.φ '' {x | c.ok x})

def Realizable : Prop := ∃ M, c.Realizes M

-- Opaque also in private imports: no need to reduce to a concrete choice
-- in definitional equality.

opaque pick : { M // c.Realizable → c.Realizes M } :=
  Classical.indefiniteDescription _ (by
    by_cases h : c.Realizable
    · obtain ⟨M, hM⟩ := h
      exact ⟨M, fun _ => hM⟩
    · exact ⟨{ E := ℝ, φ := 0 }, fun h' => (h h').elim⟩)

/-- The Hilbert space for this problem. -/
def Space : Type := c.pick.val.E

instance : NormedAddCommGroup c.Space := c.pick.val.ng

instance : InnerProductSpace ℝ c.Space := c.pick.val.ip

instance : CompleteSpace c.Space := c.pick.val.cs

/-- Injection (if on tests and the product is nondegenerate). -/
def ι (x : α) : c.Space := c.pick.val.φ x

/-- Seminorm expression (before asserting validity). -/
def mag (x : α) : ℝ := Real.sqrt (c.dot x x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : Type}

def HasMap (f : α → E) (F : c.Space →L[ℝ] E) : Prop :=
  ∀ ⦃x⦄, c.ok x → F (c.ι x) = f x

open Classical in
/-- Extend from tests, when possible. -/
def map (f : α → E) : c.Space →L[ℝ] E :=
  if h : ∃ F, c.HasMap f F then h.choose else 0

def HasForm (d : Core β) (a : α → β → ℝ) (A : c.Space →L[ℝ] d.Space) : Prop :=
  ∀ ⦃x⦄, c.ok x → ∀ ⦃y⦄, d.ok y → ⟪A (c.ι x), d.ι y⟫_ℝ = a x y

open Classical in
/-- Operator extending a form on tests, when possible. -/
def form (d : Core β) (a : α → β → ℝ) : c.Space →L[ℝ] d.Space :=
  if h : ∃ A, c.HasForm d a A then h.choose else 0

end Core

/-- The L² norm expression (for compactly supported fields etc.). -/
def ltwo {α E : Type} [MeasureSpace α] [Norm E] (f : α → E) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2)

/-- Almost-everywhere statements with an L² envelope. See Pool. -/
def Pool {α : Type} [MeasureSpace α] (P : Hy α → Hy ℝ → Prop) : Prop :=
  ∃ w : Hy (α → ℝ), ∃ Z : Hy (Set α),
    Ev (∀ᵐ x, x ∈ Z) ∧
    Ev (Integrable (fun x => w x ^ 2)) ∧
    ((∫ x, w x ^ 2) ≲ 1) ∧
    ∀ (x : Hy α) (t : Hy ℝ), Ev (x ∈ Z ∧ |w x| ≤ |t|) → P x t

/-! ## The spaces

Euclidean Cartesian coordinates, spatially isotropic. The small
parameter is m; 0 for the AF limit. Ignore m<0.
-/

abbrev I3 := Fin 3
abbrev X3 := V 3
abbrev M3 := Mat 3 3

/-- Radius (isotropic). -/
def rad (x : X3) : ℝ := Real.sqrt (x ⬝ᵥ x)

/-- Regularized radius for weights. -/
def R (x : X3) : ℝ := Real.sqrt (1 + x ⬝ᵥ x)

/-- Wall defining function. -/
def z (m : ℝ) (x : X3) : ℝ := 1 - (m^2 / 4) * (x ⬝ᵥ x)

/-- Local length scale for uniform estimates. -/
def ℓ (m : ℝ) (x : X3) : ℝ := R x * z m x

def edge : ℝ := 1 + Real.sqrt 3 / 2

def ball (m : ℝ) : Set X3 := {x | 0 < z m x}

/-- Artificial fill. -/
def fill : Set X3 := {x | rad x ≤ edge}

def exterior (m : ℝ) : Set X3 := ball m \ fill

/-- Smoothly replace r by a value ≥1 in the deep interior. -/
def softRad (x : X3) : ℝ := 1 + Real.smoothTransition (2 * (rad x - 1)) * (rad x - 1)

/-- Schwarzschild conformal factor on the exterior. -/
def ψ (x : X3) : ℝ := 1 + 1 / (2 * softRad x)

/-- Smearings (lapse and shift). -/
abbrev Smear := ℝ × X3

/-- Phase components (metric and momentum). -/
abbrev Phase := M3 × M3

abbrev Smearing := X3 → Smear
abbrev FieldPair := X3 → Phase

def smearDot (a b : Smear) : ℝ := a.1 * b.1 + a.2 ⬝ᵥ b.2

def mdot (a b : M3) : ℝ := ∑ i, ∑ j, a i j * b i j

/-- Test function in spatial domain U. -/
structure Test {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (U : Set X3) (f : X3 → A) : Prop where
  smooth : ContDiff ℝ ∞ f
  cpt : HasCompactSupport f
  sub : tsupport f ⊆ U

structure PairTest (U : Set X3) (f : FieldPair) : Prop extends Test U f where
  sym (x : X3) : (f x).1.IsSymm ∧ (f x).2.IsSymm

/-- Spatial partials as array. -/
def D {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : X3 → A) (x : X3) (i : I3) : A :=
  fderiv ℝ f x (Pi.single i 1)

/-- Weighted phase variables, packaging the H¹ density slots.
Momentum last, to follow manuscript. -/
abbrev YVal := M3 × (I3 → M3) × M3

abbrev HVal := Smear × (I3 → Smear)

def yval (m : ℝ) (u : FieldPair) (x : X3) : YVal :=
  ((ℓ m x)⁻¹ • (u x).1, D (fun y => (u y).1) x, (u x).2)

def hval (m : ℝ) (ξ : Smearing) (x : X3) : HVal :=
  ((ℓ m x)⁻¹ • ξ x, D ξ x)

def ydot (v w : YVal) : ℝ :=
  mdot v.1 w.1 + (∑ i, mdot (v.2.1 i) (w.2.1 i)) + mdot v.2.2 w.2.2

def hdot (a b : HVal) : ℝ := smearDot a.1 b.1 + ∑ i, smearDot (a.2 i) (b.2 i)

/-- H² size (also for regularity weights on the wall). -/
def size2 (m : ℝ) (ξ : Smearing) (x : X3) : ℝ :=
  (ℓ m x)⁻¹ * ‖hval m ξ x‖ + ‖D (D ξ) x‖

/-- Weighted H² norm expression. -/
def cost (m : ℝ) (ξ : Smearing) : ℝ := ltwo (fun x => R x * size2 m ξ x)

/-- Weighted L² norm expression. -/
def weight (f : Smearing) : ℝ := ltwo (fun x => R x • f x)

def yCore (m : ℝ) : Core FieldPair where
  ok := PairTest (ball m)
  dot u v := ∫ x, ydot (yval m u x) (yval m v x)

def hCore (m : ℝ) : Core Smearing where
  ok := Test (ball m)
  dot ξ η := ∫ x, hdot (hval m ξ x) (hval m η x)

def eCore (m : ℝ) : Core Smearing where
  ok := Test (exterior m)
  dot := (hCore m).dot

abbrev Y (m : ℝ) := (yCore m).Space
abbrev H (m : ℝ) := (hCore m).Space
abbrev He (m : ℝ) := (eCore m).Space

/-- Isometric embedding exterior to full. -/
def incl (m : ℝ) : He m →L[ℝ] H m :=
  (eCore m).map (hCore m).ι

/-- Interior penalty. -/
def penaltyRaw (m : ℝ) (u v : FieldPair) : ℝ :=
  ∫ x in fill, ydot (yval m u x) (yval m v x)

def penalty (m : ℝ) : Y m →L[ℝ] Y m :=
  (yCore m).form (yCore m) (penaltyRaw m)

def omegaRaw (u v : FieldPair) : ℝ :=
  ∫ x, mdot (u x).2 (v x).1 - mdot (u x).1 (v x).2

/-- The symplectic form on phase space (m>0). As throughout, we use
Riesz representatives, with the operator acting on the **first** slot. -/
def symp (m : ℝ) : Y m →L[ℝ] Y m :=
  (yCore m).form (yCore m) omegaRaw

/-! ## Spatial gauge operators

B lifts to a fixed isotropic space, used to match exterior constraints.
L is a reference operator for the constraint of that lift.
-/

def tf (A : M3) : M3 := Matrix.of fun i j =>
  (A i j + A j i) / 2 - (if i = j then 1 else 0) * A.trace / 3

/-- Logarithmic derivative of z. -/
def lead (m : ℝ) (x : X3) : X3 := (-m^2 / 2 / z m x) • x

/-- Conformal strain of z^p times the vector part, divided back by z^p. -/
def strain (m p : ℝ) (φ : Smearing) (x : X3) : M3 :=
  tf (Matrix.of fun i j => (D φ x i).2 j + p * lead m x i * (φ x).2 j)

/-- Divergence, weighted by z^(-2). -/
def divW (m : ℝ) (f : X3 → M3) (x : X3) : X3 := fun j =>
  ∑ i, ((D f x i) i j - 2 * lead m x i * f x i j)

/-- Phase lift B on tests. -/
def bRaw (m : ℝ) (φ : Smearing) : FieldPair := fun x =>
  ((-(ψ x)^3 * (φ x).1 / 2) • (1 : M3), (((ψ x)^4)⁻¹ / 2) • strain m 2 φ x)

/-- Strong gauge: pairing P(u) with φ computes Ω(u, Bφ). -/
def gauge (m : ℝ) (u : FieldPair) : Smearing := fun x =>
  (-(ψ x)^3 * (u x).2.trace / 2,
    (2:ℝ)⁻¹ • divW m (fun y => ((ψ y)^4)⁻¹ • tf (u y).1) x)

/-- Density for L. -/
def lDensity (m : ℝ) (φ ξ : Smearing) (x : X3) : ℝ :=
  (∑ i, ((D φ x i).1 + lead m x i * (φ x).1) * (D ξ x i).1)
    + 3 * (m / z m x)^2 * (φ x).1 * (ξ x).1
    + mdot (strain m 2 φ x) (strain m 1 ξ x)

def lRaw (m : ℝ) (φ ξ : Smearing) : ℝ := ∫ x, lDensity m φ ξ x

/-- Strong L*. -/
def elliptic (m : ℝ) (ξ : Smearing) : Smearing := fun x =>
  ((∑ i, (-(D (D ξ) x i i).1 + lead m x i * (D ξ x i).1)) +
      3 * (m / z m x)^2 * (ξ x).1,
    -divW m (strain m 1 ξ) x)

def B (m : ℝ) : H m →L[ℝ] Y m :=
  (hCore m).map (fun φ => (yCore m).ι (bRaw m φ))

def L (m : ℝ) : H m →L[ℝ] H m :=
  (hCore m).form (hCore m) (lRaw m)

/-- Translations (time and space) and spatial rotations. -/
abbrev Modes := Smear × X3

def spin (a : X3) : M3 :=
  !![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0]

def generator (a : Modes) : Smearing := fun x =>
  (a.1.1, a.1.2 + (spin a.2).mulVec x)

def probeBall : Set X3 := {x | rad x ≤ 1.7}

/-- Extract affine coefficients if the field agrees with a generator inside the fill. -/
def moments (ξ : Smearing) : Modes :=
  (volume.real probeBall)⁻¹ • ∫ x in probeBall,
    let d := D ξ x
    let rot : X3 := (2:ℝ)⁻¹ • ![(d 1).2 2 - (d 2).2 1,
      (d 2).2 0 - (d 0).2 2, (d 0).2 1 - (d 1).2 0]
    (((ξ x).1, (ξ x).2 - (spin rot).mulVec x), rot)

def readout (m : ℝ) : H m →L[ℝ] Modes :=
  (hCore m).map moments

/-! ## Splitting and gauge -/

def reflectPoint (k : ℝ) (x : X3) : X3 :=
  ((edge - k * (rad x - edge)) / rad x) • x

/-- Smooth approximation to subtracting a reflection extension.
Outer cutoff supported in `rad ≤ edge+1/4`. -/
def clamp (δ : ℝ) (ξ : Smearing) (x : X3) : Smear :=
  Real.smoothTransition ((rad x - edge) / δ - 1) •
    (ξ x - Real.smoothTransition (2 - 8*(rad x - edge)) •
      ((3:ℝ) • ξ (reflectPoint 1 x) - (2:ℝ) • ξ (reflectPoint 2 x)))

/-- Project to zero-trace exterior space by subtracting mirror extension.
This choice will allow higher regularity (clamped H²). -/
def retreat (m : ℝ) : H m →L[ℝ] He m :=
  (hCore m).map (fun ξ => limUnder (𝓝[>] 0) (fun δ => (eCore m).ι (clamp δ ξ)))

/-- Lift after inverting the reference operator. -/
def lift (m : ℝ) : H m →L[ℝ] Y m :=
  B m ∘L (L m).inverse

/-- Adjoint (real CLM). -/
abbrev adj {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (f : E →L[ℝ] F) :
    F →L[ℝ] E :=
  f.adjoint

/-- Fixed map for lifting exterior constraints. -/
def J (m : ℝ) : He m →L[ℝ] Y m :=
  lift m ∘L adj (retreat m)

/-- The auxiliary field y, solving L*y = P(u). -/
def aux (m : ℝ) : Y m →L[ℝ] H m :=
  adj (lift m) ∘L symp m

/-- The gauge space S, as kernel of a bounded map. -/
def slice (m : ℝ) : Submodule ℝ (Y m) :=
  (adj (J m) ∘L symp m).ker

instance (m : ℝ) : CompleteSpace (slice m) :=
  (adj (J m) ∘L symp m).isClosed_ker.completeSpace_coe

/-- Orthogonal projection to S. -/
def project (m : ℝ) : Y m →L[ℝ] Y m :=
  (slice m).starProjection

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

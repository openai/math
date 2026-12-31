module

public import OAI.Analysis.HeatKernel.LebesgueOperators
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Module.TransferInstance


open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace BoundedContinuousFunction

namespace WeightedSobolev

open scoped FastNormed FastVector FastLp

/-- L² of Lebesgue measure on ℝ³. -/
abbrev SpatialL2 (E : Type) [NormedAddCommGroup E] :=
  Lp (α := R3) E 2 volume

namespace HartleySpace

/-- Totalized choice (used for operator definitions below). -/
def realizing {α : Type} [Zero α] (p : α → Prop) : α := by
  classical
  exact if h : ∃ a, p a then h.choose else 0

theorem realizing_spec {α : Type} [Zero α] {p : α → Prop}
    (h : ∃ a, p a) : p (realizing p) := by
  unfold realizing
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Elaboration trick: use `realizeFrom operator rfl candidate` to
infer the predicate from a definition `operator := realizing ...`. -/
theorem realizeFrom {α : Type} [Zero α] (y : α) {p : α → Prop} (e : y = realizing p)
    (x : α) (h : p x) : p y := e.symm ▸ realizing_spec ⟨x, h⟩

end HartleySpace

section Hartley

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cas (ξ x : R3) : ℝ :=
  Real.cos (2 * π * ⟪ξ, x⟫) + Real.sin (2 * π * ⟪ξ, x⟫)

def hartleyIntegral (f : R3 → E) (ξ : R3) : E :=
  ∫ x, cas ξ x • f x

/-- Agreement with the integral formula on L¹∩L². -/
def HartleySpace.HasKernel (T : SpatialL2 E →L[ℝ] SpatialL2 E) : Prop :=
  ∀ f : SpatialL2 E, Integrable f → (T f : R3 → E) =ᵐ[volume] hartleyIntegral f

/-- The Hartley transform on L². -/
def hartley : SpatialL2 E →L[ℝ] SpatialL2 E := HartleySpace.realizing HartleySpace.HasKernel

end Hartley

/-- Frequency weight `⟨r⟩^order exp(rho * r^sigma)`, where `r` is the magnitude of
angular frequency and `⟨r⟩ = sqrt(1+r²)`. -/
@[ext] structure Weight where
  order : ℕ
  rho : ℝ
  sigma : ℝ
  rho_nonneg : 0 ≤ rho
  sigma_pos : 0 < sigma
  sigma_le_one : sigma ≤ 1

namespace Weight

def val (w : Weight) (ξ : R3) : ℝ :=
  Real.sqrt (1 + (2 * π * ‖ξ‖) ^ 2) ^ w.order *
  Real.exp (w.rho * (2 * π * ‖ξ‖) ^ w.sigma)

instance : CoeFun Weight (fun _ => R3 → ℝ) := ⟨val⟩

/-- Standard Sobolev weight (exponential turned off). -/
def polynomial (k : ℕ) : Weight :=
  ⟨k, 0, 1, le_rfl, one_pos, le_rfl⟩

@[simp] theorem order_polynomial (k : ℕ) : (polynomial k).order = k := rfl
@[simp] theorem rho_polynomial (k : ℕ) : (polynomial k).rho = 0 := rfl
@[simp] theorem sigma_polynomial (k : ℕ) : (polynomial k).sigma = 1 := rfl

/-- Increase polynomial order. -/
def up (w : Weight) (k : ℕ) : Weight :=
  { w with order := w.order + k }

/-- Pointwise order. -/
instance : Preorder Weight := Preorder.lift (fun w => val w)

end Weight

/-- Weighted Sobolev space of fields on ℝ³, in Fourier-Hartley coordinates.
`coeff ξ` represents `w ξ • hartleyTransform ξ`. -/
structure HartleySpace (w : Weight) (E : Type) [NormedAddCommGroup E] where
  coeff : SpatialL2 E

/-- Inhomogeneous Sobolev space of integral order `k`. -/
abbrev Sobolev (k : ℕ) (E : Type) [NormedAddCommGroup E] :=
  HartleySpace (.polynomial k) E

namespace HartleySpace

variable {w : Weight} {E : Type} [NormedAddCommGroup E]

def coeffEquiv : HartleySpace w E ≃ SpatialL2 E := ⟨coeff, mk, fun _ => rfl, fun _ => rfl⟩

/-- Seal the transported structures; this keeps type-class synthesis and
definitional equality from reducing to operations on representatives. -/
structure Transport (w : Weight) (E : Type) [NormedAddCommGroup E] where
  group : NormedAddCommGroup (HartleySpace w E)
  add : letI := group; ∀ f g : HartleySpace w E, (f + g).coeff = f.coeff + g.coeff
  isom : letI := group; Isometry (coeff : HartleySpace w E → _)
  norm : letI := group; ∀ f : HartleySpace w E, ‖f.coeff‖ = ‖f‖
  ns (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] :
    letI := group; NormedSpace 𝕜 (HartleySpace w E)
  smul {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] :
    letI := group; letI := ns 𝕜
    ∀ (c : 𝕜) (f : HartleySpace w E), (c • f).coeff = c • f.coeff

opaque transport : Transport w E := {
  group := coeffEquiv.normedAddCommGroup
  add := fun _ _ => rfl
  isom := fun _ _ => rfl
  norm := fun _ => rfl
  ns 𝕜 _ _ := by
    letI := (coeffEquiv (w := w) (E := E)).addCommGroup
    exact AddEquiv.normedSpace 𝕜 (coeffEquiv (w := w) (E := E)).addEquiv
  smul := fun _ _ => rfl
}

instance : NormedAddCommGroup (HartleySpace w E) := transport.group

theorem coeff_add (f g : HartleySpace w E) : (f + g).coeff = f.coeff + g.coeff := transport.add ..

@[simp] theorem norm_coeff (f : HartleySpace w E) : ‖f.coeff‖ = ‖f‖ := transport.norm _

section
variable (𝕜 : Type) [RCLike 𝕜]

instance [NormedSpace 𝕜 E] : NormedSpace 𝕜 (HartleySpace w E) := transport.ns 𝕜

variable {𝕜} in
theorem coeff_smul [NormedSpace 𝕜 E] (c : 𝕜) (f : HartleySpace w E) :
    (c • f).coeff = c • f.coeff := transport.smul ..

/-- Identification of the Sobolev space, in weighted Hartley coordinates, with L². -/
def coeffLIE [NormedSpace 𝕜 E] : HartleySpace w E ≃ₗᵢ[𝕜] SpatialL2 E where
  toEquiv := coeffEquiv
  map_add' := coeff_add
  map_smul' := coeff_smul
  norm_map' := norm_coeff

instance [InnerProductSpace 𝕜 E] : InnerProductSpace 𝕜 (HartleySpace w E) where
  inner f g := inner 𝕜 f.coeff g.coeff
  add_left f g h := by rw [coeff_add, inner_add_left]
  smul_left f g c := by rw [coeff_smul, inner_smul_left]
  norm_sq_eq_re_inner f := by
    rw [← norm_coeff]
    exact InnerProductSpace.norm_sq_eq_re_inner _
  conj_inner_symm f g := inner_conj_symm _ _
end

instance [CompleteSpace E] : CompleteSpace (HartleySpace w E) :=
  (show HartleySpace w E ≃ᵢ SpatialL2 E from ⟨coeffEquiv, transport.isom⟩).completeSpace_iff.mpr
    inferInstance

end HartleySpace

/-! Optional speedup; use `open scoped FastNormed FastVector FastLp FastSob`. -/

namespace FastSob

variable {w : Weight} {E : Type} [NormedAddCommGroup E]
cached_group high (HartleySpace w E)

variable {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E]
cached_action high 𝕜 (HartleySpace w E)

end FastSob

open scoped FastSob

namespace HartleySpace

variable {w : Weight} {E : Type} [NormedAddCommGroup E]
variable [NormedSpace ℝ E]

/-- The (unweighted) Hartley transform. -/
def hartleyTransform : HartleySpace w E →L[ℝ] SpatialL2 E :=
  HartleySpace.realizing fun H =>
    ∀ f, (H f : R3 → E) =ᵐ[volume] fun ξ => (w ξ)⁻¹ • f.coeff ξ

/-- Physical-space field. -/
def toL2 : HartleySpace w E →L[ℝ] SpatialL2 E :=
  hartley.comp hartleyTransform

/-- Evaluating a field: use the continuous representative whenever one
exists, otherwise use a representative as for ordinary `Lp`. -/
def rep (u : SpatialL2 E) : R3 → E := by
  classical
  exact if h : ∃ f : R3 → E, Continuous f ∧ f =ᵐ[volume] u then h.choose else u

/-- Use the continuous representative whenever one exists. -/
@[coe] def toFun (f : HartleySpace w E) : R3 → E := rep f.toL2

instance : CoeFun (HartleySpace w E) (fun _ => R3 → E) := ⟨toFun⟩

/-- Embedding, for finite-dimensional target, `2 ≤ w.order` and `2 ≤ p`. -/
def toLp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Weight}
    (p : ENNReal) [Fact (1 ≤ p)] : HartleySpace w E →L[ℝ] Leb p E :=
  realizing fun L => ∀ u : HartleySpace w E, L u =ᵐ[volume] u

/-- Make a field from a function, up to a.e. equality. -/
def ofFn (w : Weight) (f : R3 → E) : HartleySpace w E :=
  realizing fun u => (u : R3 → E) =ᵐ[volume] f

/-- A representative of the Hartley transform. -/
def HasHartleyTransform (f : HartleySpace w E) (φ : R3 → E) : Prop :=
  (f.hartleyTransform : R3 → E) =ᵐ[volume] φ

/-- Make a field from a Hartley transform. -/
def ofHart (w : Weight) (h : R3 → E) : HartleySpace w E :=
  realizing fun u => HasHartleyTransform u h

/-- Embedding (e.g. for order ≥ 2). -/
def toBoundedContinuous : HartleySpace w E →L[ℝ] (R3 →ᵇ E) :=
  realizing fun L => ∀ u x, L u x = u x

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Matrix multiplier in Hartley variables. Use when measurable
and `v ξ ‖m ξ‖ ≤ C w ξ` a.e. -/
def multiplier (v : Weight) (m : R3 → E →L[ℝ] F) :
    HartleySpace w E →L[ℝ] HartleySpace v F :=
  realizing fun L => ∀ ⦃f φ⦄, HasHartleyTransform f φ → HasHartleyTransform (L f) (fun ξ => m ξ (φ ξ))

/-- Real scalar multiplier in Hartley variables. -/
def scalar (v : Weight) (m : R3 → ℝ) : HartleySpace w E →L[ℝ] HartleySpace v E :=
  multiplier v fun ξ => m ξ • ContinuousLinearMap.id ℝ E

/-- Reflection, f ↦ f (-·). -/
def reflect : HartleySpace w E →L[ℝ] HartleySpace w E :=
  realizing fun L => ∀ ⦃f φ⦄, HasHartleyTransform f φ → HasHartleyTransform (L f) (fun ξ => φ (-ξ))

/-- Inclusion, when `v ≤ w`. -/
def toWeight (v : Weight) : HartleySpace w E →L[ℝ] HartleySpace v E :=
  scalar v (fun _ => 1)

/-- Pointwise linear map. -/
def map (g : E →L[ℝ] F) : HartleySpace w E →L[ℝ] HartleySpace w F :=
  multiplier w (fun _ => g)

/-- Pointwise bilinear map (order ≥ 2). -/
def bilinear (g : E →L[ℝ] F →L[ℝ] G) :
    HartleySpace w E →L[ℝ] HartleySpace w F →L[ℝ] HartleySpace w G :=
  realizing fun L => ∀ u u', (L u u' : R3 → G) =ᵐ[volume] fun x => g (u x) (u' x)

/-- Partial derivative as a multiplier (`v.up 1 ≤ w`). -/
protected def partialDeriv (v : Weight) (i : Fin 3) : HartleySpace w E →L[ℝ] HartleySpace v E :=
  (scalar v (fun ξ => -(2 * π) * ξ i)).comp reflect

/-- Laplacian as a multiplier (`v.up 2 ≤ w`). -/
protected def coordLaplacian (v : Weight) : HartleySpace w E →L[ℝ] HartleySpace v E :=
  scalar v fun ξ => -((2 * π * ‖ξ‖) ^ 2)

/-- Translation, f ↦ f (· + a). -/
def translate (a : R3) : HartleySpace w E →L[ℝ] HartleySpace w E :=
  realizing fun L => ∀ f, (L f : R3 → E) =ᵐ[volume] fun x => f (x + a)

/-- Dilation, f ↦ f (s • ·), for `s > 0`. -/
def dilate {k : ℕ} (s : ℝ) : Sobolev k E →L[ℝ] Sobolev k E :=
  realizing fun L => ∀ f, (L f : R3 → E) =ᵐ[volume] fun x => f (s • x)

/-- Multiply by a cosine. -/
def modCos (a : R3) : HartleySpace w E →L[ℝ] HartleySpace w E :=
  realizing fun L => ∀ f, (L f : R3 → E) =ᵐ[volume] fun x =>
    Real.cos (2 * π * ⟪a, x⟫) • f x

end HartleySpace

/-- Membership up to a.e. equality. -/
def MemSob {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Weight) (f : R3 → E) : Prop :=
  ∃ u : HartleySpace w E, (u : R3 → E) =ᵐ[volume] f

/-- Vanishing moments through total order `N`. -/
def HasVanishingMoments {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (f : R3 → E) : Prop :=
  ∀ α : Fin 3 → ℕ, ∑ i, α i ≤ N →
    Integrable (fun x : R3 => (∏ i, x i ^ α i) • f x) ∧
    ∫ x : R3, (∏ i, x i ^ α i) • f x = 0

/-!
## Sobolev operators for the whole-space NS equations

See also the heat and Oseen kernel definitions (not specific to Sobolev).
Here diffusion time t is real. The sign of stokes is **plus** heat leray div.
-/

def heatSymbol (t : ℝ) (ξ : R3) : ℝ := Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)

section
variable (𝕜 : Type) [RCLike 𝕜]

def leraySymbol (ξ : R3) : V 3 𝕜 →L[𝕜] V 3 𝕜 :=
  ContinuousLinearMap.id 𝕜 _ -
    (↑‖ξ‖ ^ 2 : 𝕜)⁻¹ • (dotCLM 𝕜 (ofRealVec 𝕜 ξ)).smulRight (ofRealVec 𝕜 ξ)

def pressureSymbol (ξ : R3) : Mat 3 3 𝕜 →L[𝕜] 𝕜 :=
  let x := ofRealVec 𝕜 ξ
  (-((↑‖ξ‖ : 𝕜) ^ 2)⁻¹) •
    (dotCLM 𝕜 x).comp (ContinuousLinearMap.apply 𝕜 (V 3 𝕜) x)

theorem leraySymbol_apply (ξ : R3) (v : V 3 𝕜) :
    leraySymbol 𝕜 ξ v =
      v - ((↑‖ξ‖ ^ 2 : 𝕜)⁻¹ • (dot (ofRealVec 𝕜 ξ) v • ofRealVec 𝕜 ξ)) := rfl

end

namespace HartleySpace

variable {w : Weight} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕜 : Type} [RCLike 𝕜]

/-- Heat operator (`t ≥ 0` and `v ≤ w`, or `t > 0`). -/
def heatTo (v : Weight) (t : ℝ) : HartleySpace w E →L[ℝ] HartleySpace v E :=
  scalar v (heatSymbol t)

/-- Heat operator (`t ≥ 0`). -/
protected abbrev heat (t : ℝ) : HartleySpace w E →L[ℝ] HartleySpace w E :=
  heatTo w t

/-- The Leray projection. -/
def leray : HartleySpace w (V 3 𝕜) →L[ℝ] HartleySpace w (V 3 𝕜) :=
  multiplier w fun ξ => (leraySymbol 𝕜 ξ).restrictScalars ℝ

/-- Constant-coefficient first-order operator (see also IsDiffOp). -/
def pdSum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (v : Weight) (A : Fin 3 → E →L[𝕜] F) :
    HartleySpace w E →L[ℝ] HartleySpace v F :=
  ∑ i, (map ((A i).restrictScalars ℝ)).comp (HartleySpace.partialDeriv v i)

/-- Gradient (`v.up 1 ≤ w`). -/
protected def grad (v : Weight) : HartleySpace w 𝕜 →L[ℝ] HartleySpace v (V 3 𝕜) :=
  pdSum v gradCoeff

/-- Curl (`v.up 1 ≤ w`). -/
protected def curl (v : Weight) : HartleySpace w (V 3 𝕜) →L[ℝ] HartleySpace v (V 3 𝕜) :=
  pdSum v curlCoeff

/-- Matrix divergence (`v.up 1 ≤ w`). -/
protected def matrixDivergence (v : Weight) :
    HartleySpace w (Mat 3 3 𝕜) →L[ℝ] HartleySpace v (V 3 𝕜) :=
  pdSum v matDivCoeff

/-- Heat × Leray × divergence (`t ≥ 0` and `v.up 1 ≤ w`, or `t > 0`). -/
def stokesTo (v : Weight) (t : ℝ) : HartleySpace w (Mat 3 3 𝕜) →L[ℝ] HartleySpace v (V 3 𝕜) :=
  (leray.comp (HartleySpace.matrixDivergence v)).comp (heatTo (v.up 1) t)

/-- Heat × Leray × divergence (`t > 0`). -/
protected abbrev stokes (t : ℝ) : HartleySpace w (Mat 3 3 𝕜) →L[ℝ] HartleySpace w (V 3 𝕜) :=
  stokesTo w t

/-- Pointwise tensor product (order ≥ 2). -/
protected def outer : HartleySpace w (V 3 𝕜) →L[ℝ] HartleySpace w
    (V 3 𝕜) →L[ℝ] HartleySpace w (Mat 3 3 𝕜) :=
  bilinear ((outerCLM 𝕜).bilinearRestrictScalars ℝ)

/-- The scalar potential: `P div = div + grad pressure`. -/
def pressure : HartleySpace w (Mat 3 3 𝕜) →L[ℝ] HartleySpace w 𝕜 :=
  multiplier w fun ξ => (pressureSymbol 𝕜 ξ).restrictScalars ℝ

end HartleySpace
end WeightedSobolev

end

end OAI.Analysis.Fourier

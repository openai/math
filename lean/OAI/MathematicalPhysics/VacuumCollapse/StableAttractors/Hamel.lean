module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear extensions to rough inputs

To simplify the algebra of identities, package operations such as
derivatives and integrals as genuine linear maps, using arbitrary linear extensions
off their natural domains. No continuity/locality there is asserted or needed.

Use the `exists_extend` / `exists_integral` lemmas with a choice of scalars (e.g. ℝ or ℂ),
or see the corresponding definitions which fix a real-linear extension. For derivatives,
`fderiv 𝕜` and `dir 𝕜` use the same extension as each other for any given `𝕜`,
but beware: choices here need not be compatible across 𝕜 or across target spaces.
On the good domain, use the `_eq` lemmas to return to the usual operations.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel

set_option autoImplicit false

section Extend

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

theorem exists_extend (R : Type*) [DivisionRing R] [Module R E] [Module R F]
    (f : E → F) (good : E → Prop)
    (hzero : good 0)
    (hadd : ∀ {x y}, good x → good y → good (x + y))
    (hsmul : ∀ (c : R) {x}, good x → good (c • x))
    (fadd : ∀ {x y}, good x → good y → f (x + y) = f x + f y)
    (fsmul : ∀ (c : R) {x}, good x → f (c • x) = c • f x) :
    ∃ L : E →ₗ[R] F, ∀ x, good x → L x = f x := by
  let p : Submodule R E := ⟨⟨⟨{x | good x}, hadd⟩, hzero⟩, hsmul⟩
  let g : p →ₗ[R] F :=
    ⟨⟨fun x => f x, fun x y => fadd x.property y.property⟩, fun c x => fsmul c x.property⟩
  obtain ⟨L, hL⟩ := g.exists_extend
  exact ⟨L, fun x hx => DFunLike.congr_fun hL ⟨x, hx⟩⟩

variable [Module ℝ E] [Module ℝ F]

/-- Fixes a linear extension (if any) from the good domain. -/
def extend (f : E → F) (good : E → Prop) : E →ₗ[ℝ] F :=
  open Classical in
  if h : ∃ g : E →ₗ[ℝ] F, ∀ x, good x → g x = f x then h.choose else 0

theorem extend_eq (f : E → F) (good : E → Prop)
    (hzero : good 0)
    (hadd : ∀ {x y}, good x → good y → good (x + y))
    (hsmul : ∀ (c : ℝ) {x}, good x → good (c • x))
    (fadd : ∀ {x y}, good x → good y → f (x + y) = f x + f y)
    (fsmul : ∀ (c : ℝ) {x}, good x → f (c • x) = c • f x)
    {x} (hx : good x) : extend f good x = f x := by
  have hex := exists_extend ℝ f good hzero hadd hsmul fadd fsmul
  rw [extend, dite_eq_left hex]
  exact hex.choose_spec _ hx

end Extend

section Integrals

open MeasureTheory

variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace α]

theorem exists_integral (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (μ : Measure α) :
    ∃ L : (α → E) →ₗ[𝕜] E, ∀ f, Integrable f μ → L f = ∫ i, f i ∂μ :=
  exists_extend 𝕜 (fun f : α → E => ∫ i, f i ∂μ) (fun f => Integrable f μ)
    (integrable_zero _ _ _) Integrable.add (fun c {_} h => h.smul c)
    integral_add (fun c {_} _ => integral_smul c _)

def integral (μ : Measure α) : (α → E) →ₗ[ℝ] E :=
  (exists_integral ℝ μ).choose

theorem integral_eq {μ : Measure α} {f : α → E} (hf : Integrable f μ) :
    integral μ f = ∫ i, f i ∂μ :=
  (exists_integral ℝ μ).choose_spec f hf

end Integrals

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

section

variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

private theorem exists_fderiv (x : E) :
    ∃ L : (E → F) →ₗ[𝕜] (E →L[ℝ] F), ∀ f, DifferentiableAt ℝ f x → L f = _root_.fderiv ℝ f x :=
  exists_extend 𝕜 (fun f : E → F => _root_.fderiv ℝ f x) (fun f => DifferentiableAt ℝ f x)
    (differentiableAt_const _) DifferentiableAt.add (fun c {_} h => h.const_smul c)
    fderiv_add (fun c {_} h => fderiv_const_smul h c)

/-- The real derivative, extended `𝕜`-linearly. -/
def fderiv : (E → F) →ₗ[𝕜] (E → E →L[ℝ] F) :=
  LinearMap.pi fun x => (exists_fderiv 𝕜 x).choose

theorem fderiv_eq {f : E → F} {x} (hf : DifferentiableAt ℝ f x) :
    fderiv 𝕜 f x = _root_.fderiv ℝ f x :=
  (exists_fderiv 𝕜 x).choose_spec f hf

def dir (v : E) : (E → F) →ₗ[𝕜] (E → F) where
  toFun f x := fderiv 𝕜 f x v
  map_add' f g := by funext x; rw [map_add]; rfl
  map_smul' c f := by funext x; rw [map_smul]; rfl

theorem dir_apply (v : E) (f : E → F) (x : E) : dir 𝕜 v f x = fderiv 𝕜 f x v := by rfl

end

variable {ι : Type} [Axes E ι]

def pd (i : ι) : (E → F) →ₗ[ℝ] (E → F) := dir ℝ (axis E i)

theorem pd_eq {f : E → F} {x} (hf : DifferentiableAt ℝ f x) (i : ι) :
    pd i f x = StableAttractors.pd i f x := by
  rw [pd, dir_apply, fderiv_eq ℝ hf]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel

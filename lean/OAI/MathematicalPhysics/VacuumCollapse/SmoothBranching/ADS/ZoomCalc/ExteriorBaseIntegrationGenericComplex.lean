module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-! # Complex linearity of integration -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

open scoped ComplexConjugate

section
variable [Zoom] {α : Type} (μ : MeasureZ α)

theorem re_integralZ (f : α → KC) :
    (integralZ μ f).re = ∫ᶻ x, (f x).re ∂μ :=
  map_integralZ μ f KC.reₗ

theorem im_integralZ (f : α → KC) :
    (integralZ μ f).im = ∫ᶻ x, (f x).im ∂μ :=
  map_integralZ μ f KC.imₗ

theorem coe_integralZ (f : α → K) :
    ((integralZ μ f : K) : KC) = ∫ᶻ x, (f x : KC) ∂μ :=
  map_integralZ μ f (Algebra.linearMap K KC)

theorem conj_integralZ (f : α → KC) :
    conj (integralZ μ f) = ∫ᶻ x, conj (f x) ∂μ := by
  apply KC.ext
  · simp only [KC.conj_re, re_integralZ]
  · simp only [KC.conj_im, im_integralZ, integralZ_neg]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Module KC A] [IsScalarTower K KC A]

theorem integralZ_csmul (c : KC) (f : α → A) :
    (∫ᶻ x, c • f x ∂μ) = c • integralZ μ f :=
  (map_integralZ μ f ((LinearMap.lsmul KC A c).restrictScalars K)).symm

theorem integralZ_csmul_const (f : α → KC) (x : A) :
    (∫ᶻ a, f a • x ∂μ) = integralZ μ f • x :=
  (map_integralZ μ f ((LinearMap.toSpanSingleton KC A x).restrictScalars K)).symm

theorem integralZ_const_mul_c (c : KC) (f : α → KC) :
    (∫ᶻ x, c * f x ∂μ) = c * integralZ μ f :=
  integralZ_csmul μ _ _

theorem integralZ_mul_const_c (f : α → KC) (c : KC) :
    (∫ᶻ x, f x * c ∂μ) = integralZ μ f * c :=
  integralZ_csmul_const μ _ _

theorem map_integralZ_c {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Module KC B] [IsScalarTower K KC B]
    (f : α → A) (e : A →ₗ[KC] B) :
    e (integralZ μ f) = ∫ᶻ x, e (f x) ∂μ :=
  map_integralZ μ f (e.restrictScalars K)

end

/-! Liftability for bilinear operations -/

section
variable [Zoom]
variable {X P : Type} [Reps X P] {s : Set X}
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {C T : Type} [AddCommGroup C] [Module K C]
  [Reps C T] [AddCommGroup T] [SMul ℝ T] [RepsGroup C T] [RepsSMul K ℝ C T]

theorem LiftsOn.bilinear {f : X → A} {g : X → B}
    (hf : LiftsOn f s) (hg : LiftsOn g s) (e : A →ₗ[K] B →ₗ[K] C) :
    LiftsOn (fun x => e (f x) (g x)) s := by
  let := Fintype.ofFinite (Cart.Index A)
  have h : LiftsOn (fun x => ∑ i, Cart.coord (f x) i • e (Cart.unit i) (g x)) s :=
    .sum fun i _ => (hf.coord.apply i).smul (hg.linear _)
  refine h.congr fun x _ => ?_
  conv => rhs; rw [← Cart.sum_coord (f x)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

variable [Module KC A] [IsScalarTower K KC A]
  [Module KC B] [IsScalarTower K KC B]
  [Module KC C] [IsScalarTower K KC C]

theorem LiftsOn.bilinear_c {f : X → A} {g : X → B}
    (hf : LiftsOn f s) (hg : LiftsOn g s) (e : A →ₗ[KC] B →ₗ[KC] C) :
    LiftsOn (fun x => e (f x) (g x)) s :=
  hf.bilinear hg (e.restrictScalars₁₂ K K)

theorem LiftsOn.csmul {f : X → KC} {g : X → A}
    (hf : LiftsOn f s) (hg : LiftsOn g s) :
    LiftsOn (fun x => f x • g x) s :=
  hf.bilinear_c hg (LinearMap.lsmul KC A)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

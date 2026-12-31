module

public import OAI.LieTheory.Langlands.SmoothBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import OAI.NumberTheory.Langlands.CompactLieBasic

/-!
# Operations on smooth functions
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg

variable {g : G} {f k : G → E} {ι : Type*}
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

lemma isC_const {c : E} : IsC n (fun _ : G => c) :=
  fun _ => contDiff_const

lemma isCAt_const {c : E} : IsCAt n (fun _ => c) g :=
  contDiffAt_const

lemma IsC.of_le (hf : IsC n f) (hmn : m ≤ n) : IsC m f :=
  fun g => (hf g).of_le hmn

lemma IsCAt.of_le (hf : IsCAt n f g) (hmn : m ≤ n) : IsCAt m f g :=
  ContDiffAt.of_le hf hmn

lemma IsC.add (hf : IsC n f) (hk : IsC n k) :
    IsC n (fun x => f x + k x) :=
  fun g => ContDiff.add (hf g) (hk g)

lemma IsCAt.add (hf : IsCAt n f g) (hk : IsCAt n k g) :
    IsCAt n (fun x => f x + k x) g :=
  ContDiffAt.add hf hk

lemma IsC.sub (hf : IsC n f) (hk : IsC n k) :
    IsC n (fun x => f x - k x) :=
  fun g => ContDiff.sub (hf g) (hk g)

lemma IsCAt.sub (hf : IsCAt n f g) (hk : IsCAt n k g) :
    IsCAt n (fun x => f x - k x) g :=
  ContDiffAt.sub hf hk

lemma IsC.neg (hf : IsC n f) :
    IsC n (fun x => -f x) :=
  fun g => ContDiff.neg (hf g)

lemma IsCAt.neg (hf : IsCAt n f g) :
    IsCAt n (fun x => -f x) g :=
  ContDiffAt.neg hf

lemma IsC.prodMk {k : G → F} (hf : IsC n f) (hk : IsC n k) :
    IsC n (fun x => (f x, k x)) :=
  fun g => ContDiff.prodMk (hf g) (hk g)

lemma IsCAt.prodMk {k : G → F} (hf : IsCAt n f g) (hk : IsCAt n k g) :
    IsCAt n (fun x => (f x, k x)) g :=
  ContDiffAt.prodMk hf hk

lemma IsC.clm_apply {f : G → E →L[ℝ] F} (hf : IsC n f) (hk : IsC n k) :
    IsC n (fun x => f x (k x)) :=
  fun g => ContDiff.clm_apply (hf g) (hk g)

lemma IsCAt.clm_apply {f : G → E →L[ℝ] F} (hf : IsCAt n f g) (hk : IsCAt n k g) :
    IsCAt n (fun x => f x (k x)) g :=
  ContDiffAt.clm_apply hf hk

lemma IsC.mul {f k : G → A} (hf : IsC n f) (hk : IsC n k) :
    IsC n (fun x => f x * k x) :=
  fun g => ContDiff.mul (hf g) (hk g)

lemma IsCAt.mul {f k : G → A} (hf : IsCAt n f g) (hk : IsCAt n k g) :
    IsCAt n (fun x => f x * k x) g :=
  ContDiffAt.mul hf hk

lemma IsC.smul [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E]
    {f : G → A} (hf : IsC n f) (hk : IsC n k) :
    IsC n (fun x => f x • k x) :=
  fun g => ContDiff.smul (hf g) (hk g)

lemma IsCAt.smul [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E]
    {f : G → A} (hf : IsCAt n f g) (hk : IsCAt n k g) :
    IsCAt n (fun x => f x • k x) g :=
  ContDiffAt.smul hf hk

lemma IsC.const_smul {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E]
    [ContinuousConstSMul R E] (c : R) (hf : IsC n f) :
    IsC n (fun x => c • f x) :=
  fun g => ContDiff.const_smul c (hf g)

lemma IsCAt.const_smul {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E]
    [ContinuousConstSMul R E] (c : R) (hf : IsCAt n f g) :
    IsCAt n (fun x => c • f x) g :=
  ContDiffAt.const_smul c hf

lemma IsC.sum {f : ι → G → E} {s : Finset ι}
    (h : ∀ i ∈ s, IsC n (f i)) : IsC n (fun x => ∑ i ∈ s, f i x) :=
  fun g => ContDiff.sum fun i hi => h i hi g

lemma IsCAt.sum {f : ι → G → E} {s : Finset ι}
    (h : ∀ i ∈ s, IsCAt n (f i) g) : IsCAt n (fun x => ∑ i ∈ s, f i x) g :=
  ContDiffAt.sum h

section Pi
variable [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, NormedSpace ℝ (V i)] {f : G → ∀ i, V i}

lemma isCAt_pi : IsCAt n f g ↔ ∀ i, IsCAt n (fun x => f x i) g :=
  contDiffAt_pi

lemma isC_pi : IsC n f ↔ ∀ i, IsC n (fun x => f x i) :=
  ⟨fun h i g => contDiff_pi.mp (h g) i,
    fun h g => contDiff_pi.mpr fun i => h i g⟩

end Pi

lemma IsC.postcomp (hf : IsC n f) {φ : E → F} (h : ContDiff ℝ n φ) :
    IsC n (fun x => φ (f x)) :=
  fun g => h.comp (hf g)

lemma IsC.clm (hf : IsC n f) (φ : E →L[ℝ] F) : IsC n (fun x => φ (f x)) :=
  hf.postcomp φ.contDiff

variable [IsMatrixLie G] [IsMatrixLie H]

lemma IsCAt.postcomp (hf : IsCAt n f g) {φ : E → F} (h : ContDiffAt ℝ n φ (f g)) :
    IsCAt n (fun x => φ (f x)) g := by
  refine ContDiffAt.comp (g := φ) (f := fun X => f (g * exp X)) _ ?_ hf
  rwa [exp_zero, mul_one]

lemma IsCAt.clm (hf : IsCAt n f g) (φ : E →L[ℝ] F) : IsCAt n (fun x => φ (f x)) g :=
  hf.postcomp φ.contDiff.contDiffAt

/-- Criterion for smoothness of a composite via plots. -/
lemma IsCAt.comp {φ : H → G} {h : H} (hf : IsCAt n f (φ h))
    (hφ : PlotAt n (fun X => φ (h * exp X)) 0) :
    IsCAt n (fun x => f (φ x)) h :=
  IsCAt.comp_plotAt (f := f) (by simpa only [exp_zero, mul_one]) hφ

lemma IsC.comp {φ : H → G} (hf : IsC n f)
    (hφ : ∀ h, PlotAt n (fun X => φ (h * exp X)) 0) :
    IsC n (fun x => f (φ x)) :=
  isC_iff_isCAt.mpr fun h => (hf.isCAt _).comp (hφ h)

lemma IsCAt.comp_hom {φ : H →ₜ* G} {h : H} (hf : IsCAt n f (φ h)) :
    IsCAt n (fun x => f (φ x)) h :=
  hf.comp ((plotAt_coord ..).map φ)

lemma IsC.comp_hom (hf : IsC n f) (φ : H →ₜ* G) :
    IsC n (fun x => f (φ x)) :=
  hf.comp fun _ => (plotAt_coord ..).map φ

lemma IsCAt.comp_inv (hf : IsCAt n f g⁻¹) :
    IsCAt n (fun x => f x⁻¹) g :=
  hf.comp (plotAt_coord ..).inv

lemma IsC.comp_inv (hf : IsC n f) :
    IsC n (fun x => f x⁻¹) :=
  hf.comp fun _ => (plotAt_coord ..).inv

lemma IsCAt.comp_mul_left {a : G} (hf : IsCAt n f (a * g)) :
    IsCAt n (fun x => f (a * x)) g :=
  hf.comp ((plotAt_const _).mul (plotAt_coord ..))

lemma IsC.comp_mul_left (hf : IsC n f) (a : G) :
    IsC n (fun x => f (a * x)) :=
  hf.comp fun _ => (plotAt_const _).mul (plotAt_coord ..)

lemma IsCAt.comp_mul_right {a : G} (hf : IsCAt n f (g * a)) :
    IsCAt n (fun x => f (x * a)) g :=
  hf.comp (φ := fun x => x * a) ((plotAt_coord ..).mul (plotAt_const _))

lemma IsC.comp_mul_right (hf : IsC n f) (a : G) :
    IsC n (fun x => f (x * a)) :=
  hf.comp fun _ => (plotAt_coord ..).mul (plotAt_const _)

end OAI.LieTheory.Langlands

module

public import OAI.NumberTheory.Langlands.AG.QC.Kernel
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The category QC is abelian for schemes

Kernels are tested on charts, cokernels pointwise. Thus the comparison from
coimage to image is invertible by testing on charts.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

open CategoryTheory Limits
variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}
variable {K M N : QC X}

lemma exact_cokernel_app (f : M ⟶ N) (x : X A) :
    Function.Exact (f.app x) ((cokernel.π f).app x) := by
  let s := (ShortComplex.mk _ _ (cokernel.condition f)).map (ev x)
  suffices h : s.Exact from
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact s).mp h
  exact s.exact_of_g_is_cokernel
    (CokernelCofork.isColimitMapCoconeEquiv _ _
      (isColimitOfPreserves (ev x) (cokernelIsCokernel f)))

lemma surjective_cokernel_app (f : M ⟶ N) (x : X A) :
    Function.Surjective ((cokernel.π f).app x) :=
  (ModuleCat.epi_iff_surjective ((ev x).map (cokernel.π f))).mp inferInstance

variable [IsScheme X]

lemma isChartKernel_of_isLimit {i : K ⟶ M} {f : M ⟶ N}
    {e : i ≫ f = 0} (h : IsLimit (KernelFork.ofι i e)) :
    IsChartKernel i f := by
  let s {A} (x : X A) := (ShortComplex.mk _ _ e).map (ev x)
  let t {A} (x : X A) (hx : IsChart x) :
      IsLimit (KernelFork.ofι _ (s x).zero) :=
    letI := ev_preserves_kernel hx f
    KernelFork.isLimitMapConeEquiv _ _ (isLimitOfPreserves (ev x) h)
  constructor
  · exact fun _ x hx => (ModuleCat.mono_iff_injective (s x).f).mp
      (mono_of_isLimit_fork (t x hx))
  · exact fun _ x hx =>
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (s x)).mp
        ((s x).exact_of_f_is_kernel (t x hx))

lemma isChartKernel (f : M ⟶ N) : IsChartKernel (kernel.ι f) f :=
  isChartKernel_of_isLimit (e := kernel.condition _) (kernelIsKernel f)

lemma isIso_coimageImageComparison (f : M ⟶ N) :
    IsIso (Abelian.coimageImageComparison f) := by
  refine isIso_of_chart _ fun _ x hx => ?_
  let p := cokernel.π (kernel.ι f)
  let g := Abelian.coimageImageComparison f
  let i := kernel.ι (cokernel.π f)
  have H (m) : i.app x (g.app x (p.app x m)) = f.app x m :=
    congrArg (fun b => b.app x m) (Abelian.coimage_image_factorisation f)
  constructor
  · rintro a b h
    obtain ⟨u, rfl⟩ : ∃ u, p.app x u = a := surjective_cokernel_app _ x a
    obtain ⟨v, rfl⟩ : ∃ v, p.app x v = b := surjective_cokernel_app _ x b
    have e : f.app x (u - v) = 0 :=
      (f.app_sub ..).trans (sub_eq_zero.mpr
        ((H u).symm.trans ((congrArg (i.app x) h).trans (H v))))
    exact sub_eq_zero.mp ((p.app_sub ..).symm.trans
      ((exact_cokernel_app _ x _).mpr (((isChartKernel f).exact x hx _).mp e)))
  · intro y
    have hh := isChartKernel (cokernel.π f)
    obtain ⟨m, e⟩ := (exact_cokernel_app f x (i.app x y)).mp
      ((hh.exact x hx _).mpr ⟨y, rfl⟩)
    exact ⟨p.app x m, hh.injective x hx ((H m).trans e)⟩

instance : Abelian (QC X) :=
  letI := @isIso_coimageImageComparison _ _ X
  .ofCoimageImageComparisonIsIso

lemma ev_leftExact {x : X A} (hx : IsChart x) : PreservesFiniteLimits (ev x) := by
  have {M N : QC X} := ev_preserves_kernel hx (M := M) (N := N)
  exact Functor.preservesFiniteLimits_of_preservesKernels (ev x)

omit [IsScheme X] in
lemma surjective_of_epi (f : M ⟶ N) [Epi f] : Surjective f :=
  fun _ x => (ModuleCat.epi_iff_surjective ((ev x).map f)).mp inferInstance

omit [IsScheme X] in
lemma epi_iff (f : M ⟶ N) : Epi f ↔ Surjective f :=
  ⟨fun _ => surjective_of_epi f, Surjective.epi⟩

lemma epi_iff_chart (f : M ⟶ N) :
    Epi f ↔ ∀ ⦃A⦄ (x : X A), IsChart x → Function.Surjective (f.app x) := by
  constructor
  · exact fun _ _ x _ => surjective_of_epi f x
  · intro h
    constructor
    intro P a b e
    exact chart_hom_ext fun _ x hx n =>
      let ⟨m, p⟩ := h x hx n
      p ▸ (congrArg (fun g => g.app x m) e : a.app x (f.app x m) = b.app x (f.app x m))

lemma mono_iff_chart (f : M ⟶ N) :
    Mono f ↔ ∀ ⦃A⦄ (x : X A), IsChart x → Function.Injective (f.app x) := by
  constructor
  · intro _ A x hx
    have := ev_leftExact hx
    exact (ModuleCat.mono_iff_injective ((ev x).map f)).mp inferInstance
  · exact fun h => ⟨fun _ _ e => chart_hom_ext fun _ x hx m =>
      h x hx (congrArg (fun g => g.app x m) e)⟩

lemma exact_iff_chart (s : ShortComplex (QC X)) :
    s.Exact ↔ ∀ ⦃A⦄ (x : X A), IsChart x → Function.Exact (s.f.app x) (s.g.app x) := by
  constructor
  · intro h A x hx
    have := ev_leftExact hx
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.map (ev x))
  · intro h
    refine s.exact_iff_kernel_ι_comp_cokernel_π_zero.mpr ?_
    exact chart_hom_ext fun _ x hx m =>
      (exact_cokernel_app s.f x _).mpr
        ((h x hx _).mp (((isChartKernel s.g).exact x hx _).mpr ⟨m, rfl⟩))

lemma shortExact_iff_chart (s : ShortComplex (QC X)) :
    s.ShortExact ↔ ∀ ⦃A⦄ (x : X A), IsChart x →
      Function.Injective (s.f.app x) ∧ Function.Exact (s.f.app x) (s.g.app x) ∧
        Function.Surjective (s.g.app x) :=
  ⟨fun h _ x hx => ⟨(mono_iff_chart _).mp h.mono_f x hx,
    (exact_iff_chart _).mp h.exact x hx, (epi_iff_chart _).mp h.epi_g x hx⟩,
   fun h => {
     exact := (exact_iff_chart _).mpr (fun _ x hx => (h x hx).2.1)
     mono_f := (mono_iff_chart _).mpr (fun _ x hx => (h x hx).1)
     epi_g := (epi_iff_chart _).mpr (fun _ x hx => (h x hx).2.2) }⟩

end OAI.NumberTheory.Langlands.AG.QC

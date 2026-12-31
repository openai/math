module

public import OAI.NumberTheory.Langlands.AG.ChartHom
public import OAI.NumberTheory.Langlands.AG.QC.Colimits
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import OAI.NumberTheory.Langlands.AG.QC.ChartData
import OAI.NumberTheory.Langlands.AG.RingProperty
import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Kernels of QC modules on schemes

Pointwise kernels need not satisfy base change. However they do on charts
since the transitions are flat. This gives chart data extending to a QC
module. The categorical property is tested on charts.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.QC

open _root_.CategoryTheory Limits

variable {k : Type} [CommRing k] {X : Space k}
variable {A B : CommAlgCat.{0} k} {K L M N : QC X}

@[expose] public section

/-- Kernel on all affine charts -/
structure IsChartKernel (i : K ⟶ M) (f : M ⟶ N) : Prop where
  injective ⦃A : _⦄ (x : X A) : IsChart x → Function.Injective (i.app x)
  exact ⦃A : _⦄ (x : X A) : IsChart x → Function.Exact (i.app x) (f.app x)

end

namespace IsChartKernel

variable {i : K ⟶ M} {f : M ⟶ N} (h : IsChartKernel i f)

include h in
lemma exists_lift_chart (g : L ⟶ M) (hg : g ≫ f = 0) (x : X A) (hx : IsChart x) :
    ∃ a : L.obj x →ₗ[A] K.obj x, ∀ m, i.app x (a m) = g.app x m := by
  let t := ModuleCat.isLimitKernelFork ((ev x).map i) ((ev x).map f)
    (h.exact x hx) (h.injective x hx)
  obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' t ((ev x).map g)
    (by rw [← Functor.map_comp, hg, Functor.map_zero])
  exact ⟨a.hom, fun m => congrArg (fun b => b.hom m) ha⟩

variable [IsScheme X]

include h

public lemma condition : i ≫ f = 0 :=
  chart_hom_ext fun _ x hx m => (h.exact x hx _).mpr ⟨m, rfl⟩

public lemma mono : Mono i :=
  ⟨fun _ _ e => chart_hom_ext fun _ x hx m => h.injective x hx
    (congrArg (fun b => b.app x m) e)⟩

public lemma exists_lift (g : L ⟶ M) (hg : g ≫ f = 0) : ∃ a : L ⟶ K, a ≫ i = g := by
  choose a ha using fun A => h.exists_lift_chart (A := A) g hg
  refine Exists.imp ?_ (exists_chart_hom a ?_)
  · exact fun b hb => chart_hom_ext fun _ x hx m => by rw [comp_app, hb x hx, ha]
  · intro A B x y hx hy φ e m
    exact h.injective y hy (by rw [ha, i.naturality, ha, g.naturality])

/-- A kernel on charts is a categorical kernel. -/
public def isLimit : IsLimit (KernelFork.ofι i h.condition) :=
  KernelFork.IsLimit.ofι _ _
    (fun g hg => (h.exists_lift g hg).choose)
    (fun g hg => (h.exists_lift g hg).choose_spec)
    (fun g hg _ e =>
      letI := h.mono
      (cancel_mono i).mp (e.trans (h.exists_lift g hg).choose_spec.symm))

end IsChartKernel

namespace Kernel

variable (f : M ⟶ N)

def map {x : X A} {y : X B} (φ : A ⟶ B) (e : X.map φ x = y) :
    LinearMap.ker (f.appL x) →ₛₗ[φ.hom.toRingHom] LinearMap.ker (f.appL y) :=
  (M.mapL φ e).restrict fun m (h : f.app x m = 0) =>
    (f.naturality φ e m).trans (by rw [h, map_zero'])

def data : ChartData X where
  obj x _ := ModuleCat.of _ (LinearMap.ker (f.appL x))
  map _ _ φ e := map f φ e
  map_map _ _ _ φ ψ e d _ := Subtype.ext (M.map_map φ ψ e d _)
  isBC hx hy φ e :=
    IsBC.of_left_exact (M.isBC φ e) (N.isBC φ e) (hx.ring_flat hy e)
      (LinearMap.exact_subtype_ker_map (f.appL _)) Subtype.val_injective
      (LinearMap.exact_subtype_ker_map (f.appL _)) Subtype.val_injective
      (fun _ => rfl) (fun m => (f.naturality φ e m).symm)

end Kernel

variable [IsScheme X]

public lemma exists_chart_kernel (f : M ⟶ N) :
    ∃ (K : QC X) (i : K ⟶ M), IsChartKernel i f := by
  obtain ⟨K, e, h⟩ := (Kernel.data f).exists_qc
  let g {A} (x : X A) (hx : IsChart x) : K.obj x →ₗ[A] M.obj x :=
    (LinearMap.ker (f.appL x)).subtype.comp (e x hx).toLinearMap
  obtain ⟨i, hi⟩ := exists_chart_hom (@g)
    (fun _ _ x y hx hy φ d m => congrArg Subtype.val (h x y hx hy φ d m))
  refine ⟨K, i, ?_, ?_⟩
  · intro A x hx m n u
    rw [hi x hx, hi x hx] at u
    exact (e x hx).injective (Subtype.ext u)
  · intro A x hx m
    constructor
    · intro z
      obtain ⟨n, hn⟩ := (e x hx).surjective ⟨m, z⟩
      exact ⟨n, (hi x hx n).trans (congrArg Subtype.val hn)⟩
    · rintro ⟨n, rfl⟩
      rw [hi x hx]
      exact (e x hx n).property

public instance : HasKernels (QC X) :=
  ⟨fun f => let ⟨_, _, h⟩ := exists_chart_kernel f; ⟨⟨_, h.isLimit⟩⟩⟩

public lemma ev_preserves_kernel {x : X A} (hx : IsChart x) (f : M ⟶ N) :
    PreservesLimit (parallelPair f 0) (ev x) := by
  obtain ⟨K, i, h⟩ := exists_chart_kernel f
  refine preservesLimit_of_preserves_limit_cone h.isLimit
    ((KernelFork.isLimitMapConeEquiv _ _).symm ?_)
  exact ModuleCat.isLimitKernelFork ((ev x).map i) ((ev x).map f)
    (h.exact x hx) (h.injective x hx)

end OAI.NumberTheory.Langlands.AG.QC

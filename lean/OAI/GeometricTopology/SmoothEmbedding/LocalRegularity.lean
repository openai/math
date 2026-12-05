module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Smooth maps with invertible derivative extend to open partial homeomorphisms near a compact set of injectivity. -/

namespace OAI

@[expose] public section

/-! Neighborhoods of compact, often cornered, sets where smooth geometry is built. When working
in charts and CAD-like pieces, retain *total maps*, for use on strict subsets of their domains. -/
namespace GeometricTopology.SmoothEmbedding
open Set Function Filter Metric Topology TopologicalSpace
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
 [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Smooth in a *neighborhood* (same neighborhood for all n). -/
def SmoothNear (f : E → F) (x : E) : Prop := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

/-- Local diffeomorphism test. -/
structure RegularAt (f : E → F) (x : E) : Prop where
 smoothNear : SmoothNear f x
 invertible_derivative : ∃ A : E ≃L[ℝ] F, HasFDerivAt f (A : E →L[ℝ] F) x

/-- A chart, available on a neighborhood if the `mat` is compact. -/
structure RegularEmbedding (f : E → F) (K : Set E) : Prop where
 regularAt : ∀ x ∈ K, RegularAt f x
 inj : InjOn f K

variable {f f' : E → F} {g : F → G} {z : G → H} {x : E} {y : F} {p : G} {K U : Set E} {L : Set F}

namespace SmoothNear
variable (h : SmoothNear f x)
include h
lemma contDiffAt : ContDiffAt ℝ ∞ f x := mem_of_mem_nhds h
lemma neighborhood : ∀ᶠ y in 𝓝 x, SmoothNear f y := eventually_eventually_nhds.mpr h
lemma cont : ContinuousAt f x := h.contDiffAt.continuousAt
lemma congr_eventuallyEq (e : f' =ᶠ[𝓝 x] f) : SmoothNear f' x := by
 filter_upwards [(show ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y from h), eventually_eventually_nhds.mpr e] with y a w
 exact a.congr_of_eventuallyEq w
lemma comp (a : SmoothNear g (f x)) : SmoothNear (g ∘ f) x := by
 filter_upwards [h.neighborhood, (show ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g (f y) from h.cont a)] with y H u
 exact u.comp _ H.contDiffAt
omit h
lemma of (d : ContDiff ℝ ∞ f) : SmoothNear f x := Eventually.of_forall fun _ => d.contDiffAt
lemma contDiff (d : ∀ x : E, SmoothNear f x) : ContDiff ℝ ∞ f :=
    contDiff_iff_contDiffAt.mpr (fun x => (d x).contDiffAt)
lemma on_open (d : ContDiffOn ℝ ∞ f K) (k : K ∈ 𝓝 x) : SmoothNear f x := by
 filter_upwards [eventually_eventually_nhds.mpr k] with _ u; exact d.contDiffAt u
lemma contDiffOn (d : ∀ x ∈ K, SmoothNear f x) : ContDiffOn ℝ ∞ f K := fun x u => (d x u).contDiffAt.contDiffWithinAt
end SmoothNear

namespace RegularAt
variable (h : RegularAt f x)
include h
lemma cont : ContinuousAt f x := h.smoothNear.cont
lemma congr_eventuallyEq (e : f' =ᶠ[𝓝 x] f) : RegularAt f' x := by
 use h.smoothNear.congr_eventuallyEq e; obtain ⟨A, b⟩ := h.invertible_derivative; exact ⟨A, b.congr_of_eventuallyEq e⟩
lemma comp (a : RegularAt g (f x)) : RegularAt (g ∘ f) x := by
 use SmoothNear.comp h.smoothNear a.smoothNear; obtain ⟨A, b⟩ := h.invertible_derivative; obtain ⟨B, c⟩ := a.invertible_derivative
 exact ⟨A.trans B, c.comp x b⟩
omit h
lemma equiv (A : E ≃L[ℝ] F) : RegularAt (A : E → F) x :=
 ⟨SmoothNear.of A.contDiff, A, A.hasFDerivAt⟩
protected lemma id : RegularAt id x := equiv (ContinuousLinearEquiv.refl ℝ E)
include h
lemma prodMap (j : RegularAt z p) : RegularAt (Prod.map f z) (x, p) := by
 have d : ContDiffOn ℝ ∞ f {u| SmoothNear f u} := SmoothNear.contDiffOn fun _ => id
 have e : ContDiffOn ℝ ∞ z {u| SmoothNear z u} := SmoothNear.contDiffOn fun _ => id
 constructor
 · exact SmoothNear.on_open (d.prodMap e) (prod_mem_nhds h.smoothNear.neighborhood j.smoothNear.neighborhood)
 obtain ⟨A, b⟩ := h.invertible_derivative; obtain ⟨B, c⟩ := j.invertible_derivative
 exact ⟨A.prodCongr B, HasFDerivAt.prodMap (x, p) b c⟩
variable [CompleteSpace E]
lemma exists_partialHomeomorph : ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ (⇑e) = f := by
 obtain ⟨A, b⟩ := h.invertible_derivative; exact ⟨_, h.smoothNear.contDiffAt.mem_toOpenPartialHomeomorph_source b (by simp), rfl⟩
lemma image_mem (d : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
 obtain ⟨e, c, rfl⟩ := h.exists_partialHomeomorph; exact e.image_mem_nhds c d
lemma eventually : ∀ᶠ y in 𝓝 x, RegularAt f y := by
 obtain ⟨A, b⟩ := h.invertible_derivative
 filter_upwards [h.smoothNear.neighborhood, (show ∀ᶠ y in 𝓝 x, fderiv ℝ f y∈ range
   (fun a : E ≃L[ℝ] F=> (a : E →L[ℝ] F)) from
    (h.smoothNear.contDiffAt.continuousAt_fderiv (by simp)) (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A, b.fderiv.symm⟩))] with y v e
 obtain ⟨q, a⟩ := e; refine ⟨v, q,?_⟩; dsimp only at a; rw [a]; exact (v.contDiffAt.differentiableAt (by simp)).hasFDerivAt
lemma map_nhds : Filter.map f (𝓝 x) = 𝓝 (f x) := by
 obtain ⟨e, j, rfl⟩ := h.exists_partialHomeomorph; exact e.map_nhds_eq j
omit h
lemma inverse {e : OpenPartialHomeomorph E F} (u : ∀ x ∈ e.source, RegularAt (⇑e) x)
    (d : y ∈ e.target) : RegularAt (⇑e.symm) y := by
 have a (y) (d : y ∈ e.target) := u _ (e.map_target d)
 constructor
 · filter_upwards [e.open_target.mem_nhds d] with y d
   obtain ⟨A, b⟩ := (a y d).invertible_derivative; exact e.contDiffAt_symm d b (a y d).smoothNear.contDiffAt
 obtain ⟨A, b⟩ := (a y d).invertible_derivative; exact ⟨A.symm, e.hasFDerivAt_symm d b⟩
end RegularAt

namespace RegularEmbedding
variable (h : RegularEmbedding f K)
include h
lemma cont : ContinuousOn f K := fun x u => (h.regularAt x u).cont.continuousWithinAt
lemma mono (a : U ⊆ K) : RegularEmbedding f U := ⟨fun x b => h.regularAt x (a b), h.inj.mono a⟩
lemma congr_near (b : ∀x∈ K, f' =ᶠ[𝓝 x] f) : RegularEmbedding f' K :=
 ⟨fun x u => (h.regularAt x u).congr_eventuallyEq (b x u), h.inj.congr (fun x e => (b x e).eq_of_nhds.symm)⟩
lemma compose (a : RegularEmbedding g L) (m : MapsTo f K L) : RegularEmbedding (g ∘ f) K :=
 ⟨fun x t => (h.regularAt x t).comp (a.regularAt _ (m t)), a.inj.comp h.inj m⟩
lemma union (c : RegularEmbedding f U) (d : InjOn f (K ∪ U)) : RegularEmbedding f (K ∪ U) :=
    ⟨fun x t => t.elim (h.regularAt x) (c.regularAt x), d⟩
omit h
lemma equiv (A : E ≃L[ℝ] F) : RegularEmbedding (A : E → F) K :=
    ⟨fun _ _=> RegularAt.equiv _, A.injective.injOn⟩
protected lemma id : RegularEmbedding id K := equiv (ContinuousLinearEquiv.refl ℝ E)
include h
lemma prodMap {V} (a : RegularEmbedding z V) : RegularEmbedding (Prod.map f z) (K ×ˢ V) :=
    ⟨fun _ t => (h.regularAt _ t.1).prodMap (a.regularAt _ t.2), h.inj.prodMap a.inj⟩
variable [CompleteSpace E]
lemma open_img (d : IsOpen K) : IsOpen (f '' K) := isOpen_iff_mem_nhds.mpr (by
 rintro x ⟨y, v, rfl⟩; exact (h.regularAt y v).image_mem (d.mem_nhds v))
lemma exists_open_extension (k : IsCompact K) : ∃ L :
    Set E, IsOpen L ∧ K ⊆ L ∧ RegularEmbedding f L := by
 obtain ⟨u, a, b, c⟩ := h.inj.exists_isOpen_superset k (fun x u => (h.regularAt x u).cont) (fun x t => by
  obtain ⟨e, m, rfl⟩ := (h.regularAt x t).exists_partialHomeomorph; exact ⟨_, e.open_source.mem_nhds m, e.injOn⟩)
 exact ⟨u ∩ {x|RegularAt f x}, a.inter (isOpen_iff_mem_nhds.mpr (fun _ d => (show RegularAt f _ from d).eventually)),
   subset_inter b (fun _ y => h.regularAt _ y), fun _ h => h.2, c.mono inter_subset_left⟩
omit h in
theorem partialHomeomorph_of_open {K : Set E} (h : RegularEmbedding f K) (k : IsOpen K) : ∃ e :
    OpenPartialHomeomorph E F, e.source = K ∧ (⇑e) = f := by
 let e := h.inj.toPartialEquiv f K
 -- h.inj may change type of restricted function defeq fine
 refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e h.cont ?_ k, rfl, rfl⟩
 intro Z b
 change IsOpen ((f ∘ (Subtype.val : K → E)) '' Z)
 erw [image_comp]
 exact (h.mono (fun y v => by obtain ⟨i, d, rfl⟩ := v; exact i.prop)).open_img (k.isOpenMap_subtype_val _ b)

theorem partialHomeomorph_of_compact (k : IsCompact K) : ∃ e : OpenPartialHomeomorph E F,
    K ⊆ e.source ∧ RegularEmbedding f e.source ∧ RegularEmbedding (⇑e.symm) e.target ∧ (⇑e) = f := by
 obtain ⟨L, d, u, a⟩ := h.exists_open_extension k; obtain ⟨e, c, i⟩ := a.partialHomeomorph_of_open d
 refine ⟨e, c.symm ▸ u, c.symm ▸ a, ⟨fun _ y => ?_, e.symm.injOn⟩, i⟩
 apply RegularAt.inverse (e := e) _ y; rw [i, c]; exact a.regularAt

end RegularEmbedding
end
end GeometricTopology.SmoothEmbedding

end

end OAI

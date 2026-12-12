import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
A map smooth near a compact set, injective there and with invertible derivative at each point,
restricts to a smooth chart on an open neighborhood.
-/

/-! Neighborhoods of compact, often cornered, sets where smooth geometry is built. -/

namespace OAI.Analysis.Calculus.SmoothInverse

open Set Function Filter Metric _root_.Topology TopologicalSpace
open scoped ContDiff

noncomputable section

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
 [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Smooth in a *neighborhood* (same neighborhood for all n). -/
def SmoothNear (f : E → F) (x : E) : Prop := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

/-- Local diffeomorphism test. -/
structure RegularAt (f : E → F) (x : E) : Prop where
 smoothNear : SmoothNear f x
 hasFDerivAt_equiv : ∃ A : E ≃L[ℝ] F, HasFDerivAt f (A : E →L[ℝ] F) x

structure InjectiveRegularOn (f : E → F) (K : Set E) : Prop where
 regularAt : ∀ x ∈ K, RegularAt f x
 injOn : InjOn f K

variable {f f' : E → F} {g : F → G} {z : G → H} {x : E} {y : F} {p : G} {K U : Set E} {L : Set F}

namespace SmoothNear
variable (h : SmoothNear f x)
include h
lemma contDiffAt : ContDiffAt ℝ ∞ f x := mem_of_mem_nhds h

lemma eventually : ∀ᶠ y in 𝓝 x, SmoothNear f y := eventually_eventually_nhds.mpr h

lemma continuousAt : ContinuousAt f x := h.contDiffAt.continuousAt

lemma comp (a : SmoothNear g (f x)) : SmoothNear (g ∘ f) x := by
 filter_upwards [h.eventually, (show ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g (f y) from h.continuousAt
       a)] with y H u
 exact u.comp _ H.contDiffAt
omit h
lemma of_contDiff (d : ContDiff ℝ ∞ f) : SmoothNear f x :=
  Eventually.of_forall fun _ => d.contDiffAt

end SmoothNear

namespace RegularAt
variable (h : RegularAt f x)
include h
lemma continuousAt : ContinuousAt f x := h.smoothNear.continuousAt

omit h

include h

variable [CompleteSpace E]

lemma exists_partialHomeomorph : ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ (⇑e) = f := by
 obtain ⟨A, b⟩ := h.hasFDerivAt_equiv; exact ⟨_, h.smoothNear.contDiffAt.mem_toOpenPartialHomeomorph_source b (by simp), rfl⟩

lemma image_mem_nhds (d : U∈𝓝 x) : f '' U ∈ 𝓝 (f x) := by
 obtain ⟨e, c, rfl⟩ := h.exists_partialHomeomorph; exact e.image_mem_nhds c d

lemma eventually : ∀ᶠ y in 𝓝 x, RegularAt f y := by
 obtain ⟨A, b⟩ := h.hasFDerivAt_equiv
 filter_upwards [h.smoothNear.eventually, (show ∀ᶠ y in 𝓝 x, fderiv ℝ f y ∈ range
   (fun a : E ≃L[ℝ] F => (a : E →L[ℝ] F)) from
    (h.smoothNear.contDiffAt.continuousAt_fderiv (by simp)) (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A, b.fderiv.symm⟩))] with y v e
 obtain ⟨q, a⟩ := e; refine ⟨v, q, ?_⟩; dsimp only at a; rw [a]; exact (v.contDiffAt.differentiableAt (by simp)).hasFDerivAt

omit h
lemma symm {e : OpenPartialHomeomorph E F} (u : ∀x ∈ e.source, RegularAt (⇑e) x)
    (d : y ∈ e.target) :
    RegularAt (⇑e.symm) y := by
 have a (y) (d : y ∈ e.target) := u _ (e.map_target d)
 constructor
 · filter_upwards [e.open_target.mem_nhds d] with y d
   obtain ⟨A, b⟩ := (a y d).hasFDerivAt_equiv; exact e.contDiffAt_symm d b (a y d).smoothNear.contDiffAt
 obtain ⟨A, b⟩ := (a y d).hasFDerivAt_equiv; exact ⟨A.symm, e.hasFDerivAt_symm d b⟩

end RegularAt

namespace InjectiveRegularOn
variable (h : InjectiveRegularOn f K)
include h
lemma continuousOn : ContinuousOn f K :=
  fun x u => (h.regularAt x u).continuousAt.continuousWithinAt

lemma mono (a : U ⊆ K) : InjectiveRegularOn f U := ⟨fun x b => h.regularAt x (a b), h.injOn.mono a⟩

omit h

include h

variable [CompleteSpace E]

lemma isOpen_image (d : IsOpen K) : IsOpen (f '' K) := isOpen_iff_mem_nhds.mpr (by
 rintro x ⟨y, v, rfl⟩; exact (h.regularAt y v).image_mem_nhds (d.mem_nhds v))

lemma exists_open_superset (k : IsCompact K) :
    ∃ L : Set E, IsOpen L ∧ K ⊆ L ∧ InjectiveRegularOn f L := by
 obtain ⟨u, a, b, c⟩ :=
   h.injOn.exists_isOpen_superset k (fun x u => (h.regularAt x u).continuousAt) (fun x t => by
  obtain ⟨e, m, rfl⟩ := (h.regularAt x t).exists_partialHomeomorph; exact ⟨_, e.open_source.mem_nhds m, e.injOn⟩)
 exact ⟨u∩{x|RegularAt f x}, a.inter (isOpen_iff_mem_nhds.mpr (fun _ d=> (show RegularAt f _ from d).eventually)),
   subset_inter b (fun _ y => h.regularAt _ y), fun _ h => h.2, c.mono inter_subset_left⟩

omit h in
theorem exists_partialHomeomorph {K : Set E} (h : InjectiveRegularOn f K) (k : IsOpen K) :
    ∃ e : OpenPartialHomeomorph E F, e.source = K ∧ (⇑e) = f := by
 let e := h.injOn.toPartialEquiv f K

 refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e h.continuousOn ?_ k, rfl, rfl⟩
 intro Z b
 change Set K at Z
 change IsOpen Z at b
 change IsOpen ((f ∘ (Subtype.val : K → E)) '' Z)
 rw [image_comp]
 exact (h.mono (fun y v => by obtain ⟨i, d, rfl⟩ := v; exact i.prop)).isOpen_image (k.isOpenMap_subtype_val _ b)

theorem exists_regular_chart (k : IsCompact K) : ∃ e : OpenPartialHomeomorph E F,
    K ⊆ e.source ∧ InjectiveRegularOn f e.source ∧ InjectiveRegularOn (⇑e.symm) e.target ∧ (⇑e) =
      f := by
 obtain ⟨L, d, u, a⟩ := h.exists_open_superset k; obtain ⟨e, c, i⟩ := a.exists_partialHomeomorph d
 refine ⟨e, c.symm ▸ u, c.symm ▸ a, ⟨fun _ y => ?_, e.symm.injOn⟩, i⟩
 apply RegularAt.symm (e := e) _ y; rw [i, c]; exact a.regularAt

end InjectiveRegularOn

lemma SmoothNear.differentiableAt (h : SmoothNear f x) : DifferentiableAt ℝ f x :=
  h.contDiffAt.differentiableAt (by simp)

lemma RegularAt.exists_regular_chart [CompleteSpace E] (h : RegularAt f x) :
    ∃ e : OpenPartialHomeomorph E F,
      x ∈ e.source ∧ InjectiveRegularOn f e.source ∧
        InjectiveRegularOn (⇑e.symm) e.target ∧ (⇑e) = f := by
  have hs : InjectiveRegularOn f {x} := ⟨by simpa using h, injOn_singleton f x⟩
  obtain ⟨e, hx, he, hi, hf⟩ := hs.exists_regular_chart isCompact_singleton
  exact ⟨e, hx rfl, he, hi, hf⟩

end

end OAI.Analysis.Calculus.SmoothInverse

namespace OAI.Analysis.Calculus.SmoothInverse

open Set Function Metric Filter _root_.Topology TopologicalSpace Manifold
open scoped NNReal ContDiff Manifold

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E}

theorem exists_smooth_cutoff (k : IsCompact K) (u : IsOpen U) (d : K ⊆ U) :
    ∃ b : E→ℝ, ContDiff ℝ ∞ b ∧ tsupport b ⊆ U ∧ HasCompactSupport b ∧
      (∀ᶠ x in 𝓝ˢ K, b x = 1) ∧ ∀x, b x ∈ Icc 0 1 := by
 obtain ⟨V, h, v, t, a⟩ := exists_open_between_and_isCompact_closure k u d
 obtain ⟨b, j, w, s⟩ :=
   exists_contMDiffMap_one_nhds_of_subset_interior (n:=⊤) 𝓘(ℝ, E) k.isClosed
     (h.interior_eq.symm ▸ v)
 have B : tsupport (⇑b) ⊆ closure V :=
   closure_mono fun x f => Classical.byContradiction (fun t => f (w x t))
 exact ⟨b, b.contMDiff.contDiff, B.trans t, a.of_isClosed_subset (isClosed_tsupport _) B, j, s⟩

end

end OAI.Analysis.Calculus.SmoothInverse

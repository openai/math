import Mathlib.Geometry.Manifold.SmoothEmbedding
import OAI.Geometry.Skein.EmbeddedBall

/-!
Local flattening charts realize a codimension-two subset with a prescribed conormal frame as a
smooth embedded submanifold.
-/

/-! The ambient manifold has charts over a real vector space E. -/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Manifold _root_.Topology
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

abbrev SliceModel (d : ℕ) := Euclidean d × Euclidean 2

abbrev normalProjection (d : ℕ) : SliceModel d →L[ℝ] Euclidean 2 :=
  ContinuousLinearMap.snd ℝ (Euclidean d) _

universe uE uF uM uN
variable (E : Type uE) (F : Type uF) (M : Type uM) (N : Type uN)
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

variable (d : ℕ)

structure FramedSubmanifold where
  /-- Underlying embedded subset (intended intrinsic dimension d). -/
  support : Set M
  /-- Conormal pair at each point, zero off the support. -/
  frame : M → E →L[ℝ] Euclidean 2
  frame_zero_off_support : ∀ x ∉ support, frame x = 0
  /-- Flattening charts carrying the conormal pair. -/
  exists_flattening_chart : ∀ x ∈ support, ∃ c : Manifold.SmoothPartialEquiv E (SliceModel d) M (SliceModel d), x ∈ c.source ∧
    ∀ y ∈ c.source,
      ((c y).2 = 0 ↔ y ∈ support) ∧
      (y ∈ support → frame y = (normalProjection d).comp (c.tangent y))

variable {E F M N d}

namespace FramedSubmanifold

@[ext] lemma ext {s s' : FramedSubmanifold E M d} (hs : s.support = s'.support)
    (hf : ∀ x ∈ s.support, s.frame x = s'.frame x) : s = s' := by
  have he : s.frame = s'.frame := by
    funext x
    by_cases h : x ∈ s.support
    · exact hf x h
    · rw [s.frame_zero_off_support x h, s'.frame_zero_off_support x (hs ▸ h)]
  cases s; cases s'; cases hs; cases he; rfl

variable (s s' : FramedSubmanifold E M d)

lemma frame_surj {x : M} (hx : x ∈ s.support) : Surjective (s.frame x) := by
  obtain ⟨c, hc, hf⟩ := s.exists_flattening_chart x hx
  rw [(hf x hc).2 hx]
  intro z
  obtain ⟨y, hy⟩ := (c.tangentIso hc).surjective ((0, z) : SliceModel d)
  exact ⟨y, congrArg Prod.snd hy⟩

lemma frame_ne {x : M} : s.frame x ≠ 0 ↔ x ∈ s.support := by
  refine ⟨fun h => ?_, fun h he => ?_⟩
  · by_contra hc
    exact h (s.frame_zero_off_support _ hc)
  · obtain ⟨z, hz⟩ := exists_ne (0 : Euclidean 2)
    obtain ⟨v, hv⟩ := s.frame_surj h z
    rw [he] at hv
    exact hz hv.symm

lemma support_not_mem_nhds (x : M) : s.support ∉ 𝓝 x := by
  intro h
  have hx := mem_of_mem_nhds h
  obtain ⟨c, hc, hf⟩ := s.exists_flattening_chart x hx
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp
    (inter_mem h (c.open_source.mem_nhds hc))
  have hop := c.isOpen_image ho (hU.trans inter_subset_right)
  have hv : c x ∈ c '' U := mem_image_of_mem _ hu
  have hnear := hop.mem_nhds hv
  obtain ⟨V, hV, T, hT, hne⟩ := mem_nhds_prod_iff.mp hnear

  have ht0 : T ∈ 𝓝 (0 : Euclidean 2) := by
    change T ∈ 𝓝 ((c x).2) at hT
    rwa [(hf x hc).1.mpr hx] at hT
  have hh : T ∩ {0}ᶜ ∈ 𝓝[≠] (0 : Euclidean 2) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds ht0) self_mem_nhdsWithin
  obtain ⟨z, hz, hn⟩ := Filter.nonempty_of_mem hh
  obtain ⟨y, hy, he⟩ := hne (show ((c x).1, z) ∈ V ×ˢ T from ⟨mem_of_mem_nhds hV, hz⟩)
  exact hn ((congrArg Prod.snd he).symm.trans ((hf y (hU hy).2).1.mpr (hU hy).1))

def pushforward (φ : Manifold.SmoothPartialEquiv E F M N) : FramedSubmanifold F N d := by
  classical
  refine {
    support := φ '' (φ.source ∩ s.support)
    frame := fun y => if y ∈ φ.target then (s.frame (φ.symm y)).comp (φ.symm.tangent y) else 0
    frame_zero_off_support := ?_
    exists_flattening_chart := ?_ }
  · intro y h
    split_ifs with ht
    · rw [s.frame_zero_off_support _ ?_, ContinuousLinearMap.zero_comp]
      exact fun hh => h ⟨φ.symm y, ⟨φ.mem_source ht, hh⟩, φ.apply_symm_apply ht⟩
    · rfl
  rintro _ ⟨x, ⟨hx, hs⟩, rfl⟩
  obtain ⟨c, hc, hf⟩ := s.exists_flattening_chart x hs
  refine ⟨φ.symm.trans c, ⟨φ.mem_target hx, by change φ.symm (φ x) ∈ c.source; rwa [φ.symm_apply_apply hx]⟩, ?_⟩
  rintro y hy
  have hy' : y ∈ φ.target ∧ φ.symm y ∈ c.source := hy
  have he : y ∈ φ '' (φ.source ∩ s.support) ↔ φ.symm y ∈ s.support := by
    constructor
    · rintro ⟨z, ⟨hz, hw⟩, rfl⟩
      rwa [φ.symm_apply_apply hz]
    · exact fun hg => ⟨φ.symm y, ⟨φ.mem_source hy'.1, hg⟩, φ.apply_symm_apply hy'.1⟩
  have hh := hf _ hy'.2
  refine ⟨hh.1.trans he.symm, fun hag => ?_⟩
  rw [ite_eq_left hy'.1, hh.2 (he.mp hag), φ.symm.tangent_trans c hy]
  rfl

variable (φ : Manifold.SmoothPartialEquiv E F M N)

lemma mem_pushforward {y : N} (ht : y ∈ φ.target) :
    y ∈ (s.pushforward φ).support ↔ φ.symm y ∈ s.support := by
  constructor
  · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
    rwa [φ.symm_apply_apply hx]
  · exact fun hg => ⟨φ.symm y, ⟨φ.mem_source ht, hg⟩, φ.apply_symm_apply ht⟩

lemma pushforward_sub_target : (s.pushforward φ).support ⊆ φ.target := by
  rintro _ ⟨x, hx, rfl⟩
  exact φ.mem_target hx.1

lemma pushforward_frame {y : N} (hy : y ∈ φ.target) :
    (s.pushforward φ).frame y = (s.frame (φ.symm y)).comp (φ.symm.tangent y) := by
  classical
  change (if _ then _ else _) = _
  rw [ite_eq_left hy]

lemma mem_pushforward_apply {x : M} (hx : x ∈ φ.source) :
    φ x ∈ (s.pushforward φ).support ↔ x ∈ s.support := by
  rw [s.mem_pushforward _ (φ.mem_target hx), φ.symm_apply_apply hx]

lemma pushforward_frame_apply {x : M} (hx : x ∈ φ.source) (v : E) :
    (s.pushforward φ).frame (φ x) ((φ.tangent x) v) = s.frame x v := by
  rw [s.pushforward_frame _ (φ.mem_target hx), φ.symm_apply_apply hx,
      ContinuousLinearMap.comp_apply,
    show φ.symm.tangent (φ x) ((φ.tangent x) v) = v from (φ.tangentIso hx).symm_apply_apply v]

universe uG uP
lemma pushforward_pushforward {G : Type uG} {P : Type uP} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace P] [ChartedSpace G P] (ψ : Manifold.SmoothPartialEquiv F G N P) :
    (s.pushforward φ).pushforward ψ = s.pushforward (φ.trans ψ) := by
  have hh : ((s.pushforward φ).pushforward ψ).support = (s.pushforward (φ.trans ψ)).support := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, x, ⟨hx, hs⟩, rfl⟩, rfl⟩
      exact ⟨x, ⟨⟨hx, hy⟩, hs⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hx, hy⟩, hs⟩, rfl⟩
      exact ⟨φ x, ⟨hy, ⟨x, ⟨hx, hs⟩, rfl⟩⟩, rfl⟩
  apply FramedSubmanifold.ext hh
  rw [hh]
  rintro _ ⟨x, ⟨⟨hx, hy⟩, _hs⟩, rfl⟩
  have ht := (φ.trans ψ).mem_target (x := x) ⟨hx, hy⟩
  rw [pushforward_frame _ _ ht, pushforward_frame _ _ ht.1, pushforward_frame _ _
      (show ψ.symm ((φ.trans ψ) x) ∈ φ.target from ht.2)]
  simp only [trans_symm_apply]
  -- Composite tangent for inverse.
  change _ = (s.frame _).comp ((ψ.symm.trans φ.symm).tangent _)
  rw [ψ.symm.tangent_trans φ.symm (show _ by exact ht)]
  rfl

@[simp] lemma pushforward_refl : s.pushforward (refl E M) = s := by
  apply FramedSubmanifold.ext
  · change id '' (univ ∩ s.support) = _; simp
  · intro x _
    rw [s.pushforward_frame _ (by trivial)]
    change (s.frame x).comp ((refl E M).tangent x) = _
    rw [tangent_refl, ContinuousLinearMap.comp_id]

@[simp] lemma pushforward_diff_symm (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    (s.pushforward f.toPartialDiffeomorph).pushforward f.symm.toPartialDiffeomorph = s := by
  rw [pushforward_pushforward]
  have he : ∀ x, (f.toPartialDiffeomorph.trans f.symm.toPartialDiffeomorph) x = x := fun _ => by simp
  have hi : ∀ x, (f.toPartialDiffeomorph.trans f.symm.toPartialDiffeomorph).symm x = x :=
    fun x => f.symm_apply_apply x
  apply FramedSubmanifold.ext
  · ext x; constructor
    · rintro ⟨z, ⟨_, hz⟩, he'⟩; rwa [← he', he]
    · exact fun h => ⟨x, ⟨by simp, h⟩, he x⟩
  · intro x _
    rw [s.pushforward_frame _ (by simp), hi x, tangent_congr _ (refl E M) (Eventually.of_forall hi),
      tangent_refl, ContinuousLinearMap.comp_id]

lemma pushforward_diff_support (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    (s.pushforward f.toPartialDiffeomorph).support = f '' s.support := by
  change f '' (univ ∩ s.support) = _; simp

lemma ext_frame (he : s.frame = s'.frame) : s = s' :=
  FramedSubmanifold.ext (by ext; rw [← s.frame_ne, he, s'.frame_ne]) fun x _ => congrFun he x

lemma dense_compl : Dense s.supportᶜ := fun x => by
  rw [closure_compl, mem_compl_iff, mem_interior_iff_mem_nhds]
  exact s.support_not_mem_nhds x

/-- Assemble a sheet from a candidate conormal frame (zero off desired support) which locally
around each nonzero value agrees with some sheet. -/
def ofLocalFrames (f : M → E →L[ℝ] Euclidean 2)
    (h : ∀ x, f x ≠ 0 → ∃ t : FramedSubmanifold E M d, f =ᶠ[𝓝 x] t.frame) :
      FramedSubmanifold E M d where
  support := {x | f x ≠ 0}
  frame := f
  frame_zero_off_support := by intro x hx; by_contra hc; exact hx hc
  exists_flattening_chart x hx := by
    obtain ⟨t, ht⟩ := h x hx
    obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp ht
    have hs : ∀ y ∈ U, f y ≠ 0 ↔ y ∈ t.support :=
      fun y hy => by rw [show f y = t.frame y from hU hy, frame_ne]
    obtain ⟨c, hc, hf⟩ := t.exists_flattening_chart x ((hs x hxU).mp hx)
    refine ⟨c.restrSource U ho, ⟨hc, hxU⟩, fun y ⟨hy, huy⟩ => ?_⟩
    refine ⟨(hf y hy).1.trans (hs y huy).symm, fun he => ?_⟩
    rw [tangent_restrSource, show f y = t.frame y from hU huy, (hf y hy).2 ((hs y huy).mp he)]

variable (E M d)

def empty : FramedSubmanifold E M d where
  support := ∅
  frame := 0
  frame_zero_off_support := fun _ _ => rfl
  exists_flattening_chart := fun _ hx => absurd hx (Set.notMem_empty _)

variable {E M d}

@[simp] lemma pushforward_empty : (empty E M d).pushforward φ = empty F N d := by
  apply FramedSubmanifold.ext
  · change φ '' (φ.source ∩ ∅) = ∅; simp
  · rintro x _
    dsimp [empty, pushforward]; split <;> simp

/-- Restrict a sheet to an open subset of the ambient. -/
def onOpen (U : Set M) (hU : IsOpen U) : FramedSubmanifold E M d :=
  s.pushforward ((refl E M).restrSource U hU)

variable (U : Set M) (hU : IsOpen U)

lemma onOpen_support : (s.onOpen U hU).support = U ∩ s.support := by
  change id '' ((univ ∩ U) ∩ s.support) = _; simp

lemma onOpen_frame {x : M} (hx : x ∈ U) : (s.onOpen U hU).frame x = s.frame x := by
  rw [onOpen, s.pushforward_frame _ (by simpa)]
  change ((s.frame x).comp ((refl E M).tangent x)) = _
  rw [tangent_refl, ContinuousLinearMap.comp_id]

lemma onOpen_frame_not {x : M} (hx : x ∉ U) : (s.onOpen U hU).frame x = 0 :=
  (s.onOpen U hU).frame_zero_off_support _ (by rw [s.onOpen_support]; exact fun h => hx h.1)

/-- Change all normal frames by the same constant isomorphism. An orientation-reversing matrix
here reverses the orientation of the sheet in any oriented ambient manifold (and choosing
the reflection fixing the first normal push-off gives orientation reversal with that
push-off unchanged). -/
def changeFrame (D : Euclidean 2 ≃L[ℝ] Euclidean 2) : FramedSubmanifold E M d where
  support := s.support
  frame x := D.toContinuousLinearMap.comp (s.frame x)
  frame_zero_off_support _ h := by rw [s.frame_zero_off_support _ h, ContinuousLinearMap.comp_zero]
  exists_flattening_chart x hx := by
    obtain ⟨c, hc, hh⟩ := s.exists_flattening_chart x hx
    let L := (ContinuousLinearEquiv.refl ℝ (Euclidean d)).prodCongr D
    refine ⟨c.trans (ofLinearEquiv L), ⟨hc, by trivial⟩, ?_⟩
    intro y hy
    refine ⟨?_, fun h => ?_⟩
    · change D (c y).2 = 0 ↔ _
      rw [← (hh y hy.1).1]
      exact map_eq_zero_iff D D.injective
    rw [(hh y hy.1).2 h, tangent_trans _ _ hy, tangent_ofLinearEquiv]
    rfl

/-- The flat plane sheet in its standard chart. -/
def slice (a : Euclidean 2) : FramedSubmanifold (SliceModel d) (SliceModel d) d where
  support := {x | x.2 = a}
  frame := by
    classical exact fun x => if x.2 = a then normalProjection d else 0
  frame_zero_off_support := by intro x hx; classical exact ite_eq_right hx
  exists_flattening_chart x hx := by
    -- Shift target by -a.
    let b : SliceModel d := (0, a)
    let f : SliceModel d ≃ₘ[ℝ] SliceModel d := {
      toFun := fun z => z - b
      invFun := fun z => z + b
      left_inv := fun z => sub_add_cancel _ _
      right_inv := fun z => add_sub_cancel_right _ _
      contMDiff_toFun := contDiff_id.sub contDiff_const |>.contMDiff
      contMDiff_invFun := contDiff_id.add contDiff_const |>.contMDiff }
    let c := f.toPartialDiffeomorph
    refine ⟨c, by trivial, fun y _ => ?_⟩
    change (y.2 - a = 0 ↔ _) ∧ _
    classical refine ⟨sub_eq_zero, fun (h : y.2 = a) => ?_⟩
    rw [ite_eq_left h, tangent, mfderiv_eq_fderiv, show (c : SliceModel d → SliceModel d) =
        (fun x => x - b) from rfl]
    change _ = (normalProjection d).comp (fderiv ℝ (fun x => id x - b) y)
    rw [fderiv_sub_const, fderiv_id, ContinuousLinearMap.comp_id]

variable {ι : Type*} [Fintype ι] (t : ι → FramedSubmanifold E M d)
  (closed : ∀ i, IsClosed (t i).support)
  (apart : Pairwise (Disjoint on (fun i => (t i).support)))
open scoped BigOperators Function

include apart
lemma sumFrame_at {i : ι} {x : M} (hx : x ∈ (t i).support) :
    (∑ j : ι, (t j).frame x) = (t i).frame x := by
  classical
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj =>
    (t j).frame_zero_off_support x fun hy => Set.disjoint_left.mp (apart hj) hy hx)]

lemma sumFrame_support (x : M) :
    (∑ j : ι, (t j).frame x) ≠ 0 ↔ ∃ j, x ∈ (t j).support := by
  constructor
  · intro he; by_contra hn; push Not at hn
    apply he
    exact Finset.sum_eq_zero fun j _ => (t j).frame_zero_off_support _ (hn j)
  · rintro ⟨j, hj⟩
    rw [sumFrame_at t apart hj]
    exact (t j).frame_ne.mpr hj

include closed
lemma sumFrame_near (i : ι) {x : M} (hx : x ∈ (t i).support) :
    ∀ᶠ y in 𝓝 x, (∑ j : ι, (t j).frame y) = (t i).frame y := by
  classical
  have hh (j : ι) : ∀ᶠ y in 𝓝 x, j ≠ i → (t j).frame y = 0 := by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ hn => (hn hj).elim
    filter_upwards [(closed j).isOpen_compl.mem_nhds
      (Set.disjoint_left.mp (apart (Ne.symm hj)) hx : x ∈ (t j).supportᶜ)] with z hz using
      fun _ => (t j).frame_zero_off_support z hz
  filter_upwards [eventually_all.mpr hh] with z hz
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj => hz j hj

def union : FramedSubmanifold E M d :=
  FramedSubmanifold.ofLocalFrames (fun x => ∑ i : ι, (t i).frame x) fun x hx => by
    obtain ⟨i, hi⟩ := (sumFrame_support t apart x).mp hx
    exact ⟨t i, sumFrame_near t closed apart i hi⟩

@[simp] lemma union_support : (union t closed apart).support = ⋃ i, (t i).support := by
  ext x; simpa [union, ofLocalFrames] using sumFrame_support t apart x

lemma union_frame {i : ι} {x : M} (hx : x ∈ (t i).support) :
    (union t closed apart).frame x = (t i).frame x :=
  sumFrame_at t apart hx

end FramedSubmanifold

end

end OAI.Geometry.Skein

/-! ## Intrinsic smooth structure on the support of a sheet -/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Manifold _root_.Topology
open _root_.Manifold Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

universe u v
variable {E : Type u} {M : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  {d : ℕ}

namespace FramedSubmanifold
variable (s : FramedSubmanifold E M d)

def flatten (x : s.support) : Manifold.SmoothPartialEquiv E (SliceModel d) M (SliceModel d) :=
  (s.exists_flattening_chart (x : M) x.prop).choose

lemma flatten_mem (x : s.support) : (x : M) ∈ (s.flatten x).source :=
  (s.exists_flattening_chart (x : M) x.prop).choose_spec.1

lemma flatten_slice (x : s.support) (y : M) (hy : y ∈ (s.flatten x).source) :
    ((s.flatten x) y).2 = 0 ↔ y ∈ s.support :=
  ((s.exists_flattening_chart (x : M) x.prop).choose_spec.2 y hy).1

lemma flatten_frame (x : s.support) (y : s.support) (hy : (y : M) ∈ (s.flatten x).source) :
    s.frame y = (normalProjection d).comp ((s.flatten x).tangent y) :=
  ((s.exists_flattening_chart (x : M) x.prop).choose_spec.2 y hy).2 y.prop

def footprint (x : s.support) : Set (Euclidean d) :=
  (fun w : Euclidean d => ((w, 0) : SliceModel d)) ⁻¹' (s.flatten x).target

def fromCoord (x : s.support) (w : Euclidean d) : s.support := by
  classical
  by_cases h : w ∈ s.footprint x
  · refine ⟨(s.flatten x).symm (w, 0), ?_⟩
    exact (s.flatten_slice x _ ((s.flatten x).mem_source h)).mp (by
      rw [(s.flatten x).apply_symm_apply h])
  exact x

lemma fromCoord_val {x : s.support} {w : Euclidean d} (hw : w ∈ s.footprint x) :
    (s.fromCoord x w : M) = (s.flatten x).symm (w, 0) := by
  classical simp [fromCoord, hw]

/-- Smooth coordinates on the intrinsic support. -/
def sheetCoord (x : s.support) : OpenPartialHomeomorph (↥s.support) (Euclidean d) :=
  let c := s.flatten x
  let U := Subtype.val ⁻¹' c.source
  let f : s.support → Euclidean d := fun y => (c y).1
  have aux (y : s.support) (hy : y ∈ U) : (f y, (0 : Euclidean 2)) = c (y : M) :=
    Prod.ext rfl ((s.flatten_slice x _ hy).mpr y.prop).symm
  have hf (y : s.support) (hy : y ∈ U) : f y ∈ s.footprint x := by
    unfold footprint; rw [mem_preimage, aux y hy]; exact c.mem_target hy
  { toFun := f
    invFun := s.fromCoord x
    source := U
    target := s.footprint x
    map_source' := hf
    map_target' := fun w hw => by
      change (s.fromCoord x w : M) ∈ c.source
      rw [s.fromCoord_val hw]; exact c.mem_source hw
    left_inv' := fun y hy => Subtype.ext (by
      rw [s.fromCoord_val (hf y hy), aux y hy]; exact c.symm_apply_apply hy)
    right_inv' := fun w hw => by
      change (c (s.fromCoord x w : M)).1 = w
      rw [s.fromCoord_val hw, c.apply_symm_apply hw]
    open_source := continuous_subtype_val.isOpen_preimage _ c.open_source
    open_target := (continuous_id.prodMk continuous_const).isOpen_preimage _ c.open_target
    continuousOn_toFun := continuous_fst.comp_continuousOn
      ((continuousOn c).comp continuous_subtype_val.continuousOn (fun _ hy => hy))
    continuousOn_invFun := by
      rw [Topology.IsInducing.continuousOn_iff Topology.IsInducing.subtypeVal]
      apply ContinuousOn.congr
        ((continuousOn c.symm).comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hw => hw))
      exact fun w hw => s.fromCoord_val hw }

instance sheetCharts : ChartedSpace (Euclidean d) (↥s.support) where
  atlas := range (s.sheetCoord)
  chartAt := s.sheetCoord
  mem_chart_source x := s.flatten_mem x
  chart_mem_atlas _ := mem_range_self _

lemma coord_inv {x : s.support} {w : Euclidean d} (hw : w ∈ (s.sheetCoord x).target) :
    (((s.sheetCoord x).symm w) : M) = (s.flatten x).symm (w, 0) := s.fromCoord_val hw

lemma patch_coord (x y : s.support) (hy : y ∈ (s.sheetCoord x).source) :
    s.flatten x (y : M) = ((s.sheetCoord x) y, 0) := Prod.ext rfl
      ((s.flatten_slice x _ hy).mpr y.prop)

instance intrinsicSmooth : IsManifold 𝓘(ℝ, Euclidean d) ∞ (↥s.support) := by
  apply isManifold_of_contDiffOn
  rintro c b ⟨x, rfl⟩ ⟨y, rfl⟩
  let c := s.sheetCoord x
  let b := s.sheetCoord y
  let cx := s.flatten x
  let cy := s.flatten y
  let T := (c.symm.trans b).source
  let P := (cx.symm.trans cy)
  let i := fun w : Euclidean d => ((w, 0) : SliceModel d)
  let f := fun w : Euclidean d => (P (i w)).1
  have hu : ∀ w ∈ T, i w ∈ P.source ∧ c.symm.trans b w = f w := by
    rintro w ⟨hw, hv⟩
    have hi := s.coord_inv hw
    constructor
    · refine ⟨hw, ?_⟩
      change cx.symm (w, 0) ∈ cy.source
      change ((c.symm w) : M) ∈ cy.source at hv
      rw [hi] at hv
      exact hv
    · change (cy (c.symm w : M)).1 = _
      rw [hi]; rfl
  have hh : ContDiffOn ℝ ∞ f T := contDiff_fst.contDiffOn.comp
    ((contMDiffOn_iff_contDiffOn.mp P.contMDiffOn).comp
      (contDiff_id.prodMk contDiff_const |>.contDiffOn) (fun w hw => (hu w hw).1)) (mapsTo_univ _ _)
  have he : ContDiffOn ℝ ∞ (c.symm.trans b) T := hh.congr fun w hw => (hu w hw).2
  simpa [mfld_simps, T, c, b] using he

def tangentInclusion (x : s.support) : Euclidean d →L[ℝ] E :=
  mfderiv (𝓡 d) 𝓘(ℝ, E) (Subtype.val : s.support → M) x

def coordIso (x : s.support) :
    Manifold.SmoothPartialEquiv (Euclidean d) (Euclidean d) (↥s.support) (Euclidean d) :=
  ofChartAt (Euclidean d) (↥s.support) x

lemma mem_coordIso_source (x y : s.support) (hy : (y : M) ∈ (s.flatten x).source) :
    y ∈ (s.coordIso x).source := hy

variable [IsManifold 𝓘(ℝ, E) ∞ M]

-- Inclusion is an immersion by adapted coordinates.
lemma isImmersionAt_inclusion (x : s.support) :
    IsImmersionAtOfComplement (Euclidean 2) (𝓡 d) 𝓘(ℝ, E) ∞ (Subtype.val : s.support → M) x := by
  let c := s.flatten x

  let D : SliceModel d ≃L[ℝ] E := (c.tangentIso (s.flatten_mem x)).symm
  let b := c.trans (ofLinearEquiv D)
  apply IsImmersionAtOfComplement.mk_of_charts D (s.sheetCoord x) b.toOpenPartialHomeomorph
  · exact s.flatten_mem x
  · exact ⟨s.flatten_mem x, by trivial⟩
  · exact IsManifold.chart_mem_maximalAtlas x
  · exact (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨b.contMDiffOn, b.symm.contMDiffOn⟩
  · exact fun _ h => ⟨h, by trivial⟩
  · intro w hw

    simp only [mfld_simps] at hw ⊢
    have hi := s.coord_inv (x := x) hw
    change D (c ((s.sheetCoord x).symm w : M)) = D (w, 0)
    rw [hi, c.apply_symm_apply hw]

lemma isEmbedding_inclusion :
    IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, E) ∞ (Subtype.val : s.support → M) := by
  have h : IsImmersionOfComplement (Euclidean 2) (𝓡 d) 𝓘(ℝ, E) ∞ (Subtype.val : s.support → M) :=
    s.isImmersionAt_inclusion
  exact ⟨h.isImmersion, Topology.IsEmbedding.subtypeVal⟩

/-- Inclusion in any of our chosen adapted charts. -/
lemma tangentInclusion_coord (x y : s.support) (hy : (y : M) ∈ (s.flatten x).source) :
    ((s.flatten x).tangent y.val).comp (s.tangentInclusion y) =
      (ContinuousLinearMap.inl ℝ (Euclidean d) (Euclidean 2)).comp ((s.coordIso x).tangent y) := by
  -- Compare via chain rule.
  let c := s.flatten x
  let i := ContinuousLinearMap.inl ℝ (Euclidean d) (Euclidean 2)
  have hh := s.isEmbedding_inclusion.contMDiff.mdifferentiable (by simp)
  have hy' := s.mem_coordIso_source x y hy
  have he : ((c : M → SliceModel d) ∘ (Subtype.val : s.support → M)) =ᶠ[𝓝 y]
      i ∘ (s.coordIso x : s.support → Euclidean d) :=
    Filter.eventuallyEq_of_mem ((s.coordIso x).open_source.mem_nhds hy')
      fun z hz => s.patch_coord x z hz
  have he' := Filter.EventuallyEq.mfderiv_eq (I := 𝓡 d) (I' := 𝓘(ℝ, SliceModel d)) he
  rw [mfderiv_comp _ (c.mdifferentiableAt (by simp) hy) (hh y),
    mfderiv_comp _ (i.contMDiff.mdifferentiable (n := ∞) (by simp) _) ((s.coordIso x).mdifferentiableAt (by simp) hy'),
    mfderiv_eq_fderiv, i.hasFDerivAt.fderiv] at he'
  exact he'

lemma tangentInclusion_flat (x y : s.support) (hy : (y : M) ∈ (s.flatten x).source)
    (v : Euclidean d) :
    (s.flatten x).tangent (y : M) (s.tangentInclusion y v) = (((s.coordIso x).tangent y v), 0) :=
  DFunLike.congr_fun (s.tangentInclusion_coord x y hy) v

/-- The framed conormal's kernel is *exactly* the tangent plane of the embedded sheet. -/
lemma frame_kernel (x : s.support) (v : E) :
    (s.frame x) v = 0 ↔ ∃ w, s.tangentInclusion x w = v := by
  let a := s.flatten x
  let c := s.coordIso x
  have hx := s.flatten_mem x
  have hw (w : Euclidean d) := s.tangentInclusion_flat x x hx w
  rw [s.flatten_frame x x hx, ContinuousLinearMap.comp_apply]
  constructor
  · intro hh
    obtain ⟨w, he⟩ := (c.tangentIso (s.mem_coordIso_source x x hx)).surjective ((a.tangent x v).1)
    refine ⟨w, (a.tangentIso hx).injective ?_⟩
    rw [tangentIso_apply, s.tangentInclusion_flat x x hx]
    exact Prod.ext he hh.symm
  · rintro ⟨w, rfl⟩
    rw [s.tangentInclusion_flat x x hx]
    rfl

end FramedSubmanifold

end

end OAI.Geometry.Skein

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
A smooth germ with invertible derivative gives local coordinates. On a compact set where the
map is injective, these coordinates extend to an open neighborhood. We also construct compactly
supported ambient motions.
-/

namespace OAI.Geometry.Manifold.LocalDiffeomorphism

open Set Function Filter Metric _root_.Topology TopologicalSpace
open scoped ContDiff

noncomputable section

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
 [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Smoothness of all orders throughout a neighborhood of the point. -/
def SmoothNear (f : E → F) (x : E) : Prop := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

/-- A smooth germ with invertible derivative. -/
structure RegularAt (f : E → F) (x : E) : Prop where
 smoothNear : SmoothNear f x
 deriv : ∃ A : E ≃L[ℝ] F, HasFDerivAt f (A : E →L[ℝ] F) x

structure RegularEmbeddingOn (f : E → F) (K : Set E) : Prop where
 regularAt : ∀ x ∈ K, RegularAt f x
 inj : InjOn f K

variable {f f' : E → F} {g : F → G} {z : G → H} {x : E} {y : F} {p : G} {K U : Set E} {L : Set F}

namespace SmoothNear
variable (h : SmoothNear f x)
include h
lemma contDiffAt : ContDiffAt ℝ ∞ f x := mem_of_mem_nhds h

lemma eventually_smoothNear : ∀ᶠ y in 𝓝 x, SmoothNear f y := eventually_eventually_nhds.mpr h

lemma continuousAt : ContinuousAt f x := h.contDiffAt.continuousAt

lemma congr (e : f' =ᶠ[𝓝 x] f) : SmoothNear f' x := by
 filter_upwards [(show ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y from h),
     eventually_eventually_nhds.mpr e] with y a w
 exact a.congr_of_eventuallyEq w

lemma comp (a : SmoothNear g (f x)) : SmoothNear (g ∘ f) x := by
 filter_upwards [h.eventually_smoothNear, (show ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g
       (f y) from h.continuousAt a)] with y H u
 exact u.comp _ H.contDiffAt
omit h
lemma of_contDiff (d : ContDiff ℝ ∞ f) : SmoothNear f x :=
  Eventually.of_forall fun _ => d.contDiffAt

lemma contDiff (d : ∀x : E, SmoothNear f x) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.mpr (fun x => (d x).contDiffAt)

lemma of_contDiffOn (d : ContDiffOn ℝ ∞ f K) (k : K∈𝓝 x) : SmoothNear f x := by
 filter_upwards [eventually_eventually_nhds.mpr k] with _ u; exact d.contDiffAt u

lemma contDiffOn (d : ∀x ∈ K, SmoothNear f x) : ContDiffOn ℝ ∞ f K :=
  fun x u => (d x u).contDiffAt.contDiffWithinAt

end SmoothNear

namespace RegularAt
variable (h : RegularAt f x)
include h
lemma continuousAt : ContinuousAt f x := h.smoothNear.continuousAt

lemma congr (e : f' =ᶠ[𝓝 x] f) : RegularAt f' x := by
 use h.smoothNear.congr e; obtain ⟨A, b⟩ := h.deriv; exact ⟨A, b.congr_of_eventuallyEq e⟩

lemma comp (a : RegularAt g (f x)) : RegularAt (g ∘ f) x := by
 use SmoothNear.comp h.smoothNear a.smoothNear; obtain ⟨A, b⟩ := h.deriv; obtain ⟨B, c⟩ := a.deriv
 exact ⟨A.trans B, c.comp x b⟩
omit h
lemma of_equiv (A : E ≃L[ℝ] F) : RegularAt (A : E → F) x :=
 ⟨SmoothNear.of_contDiff A.contDiff, A, A.hasFDerivAt⟩

protected lemma id : RegularAt id x := of_equiv (ContinuousLinearEquiv.refl ℝ E)
include h
lemma prodMap (j : RegularAt z p) : RegularAt (Prod.map f z) (x, p) := by
 have d : ContDiffOn ℝ ∞ f {u| SmoothNear f u} := SmoothNear.contDiffOn fun _=> _root_.id
 have e : ContDiffOn ℝ ∞ z {u| SmoothNear z u} := SmoothNear.contDiffOn fun _=> _root_.id
 constructor
 · exact SmoothNear.of_contDiffOn (d.prodMap e) (prod_mem_nhds h.smoothNear.eventually_smoothNear
       j.smoothNear.eventually_smoothNear)
 obtain ⟨A, b⟩ := h.deriv; obtain ⟨B, c⟩ := j.deriv
 exact ⟨A.prodCongr B, HasFDerivAt.prodMap (x, p) b c⟩

variable [CompleteSpace E]

lemma exists_openPartialHomeomorph : ∃ e : OpenPartialHomeomorph E F, x ∈ e.source ∧ (⇑e) = f := by
 obtain ⟨A, b⟩ := h.deriv; exact ⟨_, h.smoothNear.contDiffAt.mem_toOpenPartialHomeomorph_source b (by simp), rfl⟩

lemma image_mem (d : U∈𝓝 x) : f '' U ∈ 𝓝 (f x) := by
 obtain ⟨e, c, rfl⟩ := h.exists_openPartialHomeomorph; exact e.image_mem_nhds c d

lemma eventually_regularAt : ∀ᶠ y in 𝓝 x, RegularAt f y := by
 obtain ⟨A, b⟩ := h.deriv
 filter_upwards [h.smoothNear.eventually_smoothNear, (show ∀ᶠ y in 𝓝 x, fderiv ℝ f y ∈ range
   (fun a : E ≃L[ℝ] F => (a : E →L[ℝ] F)) from
    (h.smoothNear.contDiffAt.continuousAt_fderiv (by simp)) (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A, b.fderiv.symm⟩))] with y v e
 obtain ⟨q, a⟩ := e; refine ⟨v, q, ?_⟩; dsimp only at a; rw [a]; exact (v.contDiffAt.differentiableAt (by simp)).hasFDerivAt

lemma map_nhds : Filter.map f (𝓝 x)=𝓝 (f x) := by
 obtain ⟨e, j, rfl⟩ := h.exists_openPartialHomeomorph; exact e.map_nhds_eq j
omit h
lemma regularAt_symm {e : OpenPartialHomeomorph E F} (u : ∀x ∈ e.source, RegularAt (⇑e) x)
    (d : y ∈ e.target) :
    RegularAt (⇑e.symm) y := by
 have a (y) (d : y ∈ e.target) := u _ (e.map_target d)
 constructor
 · filter_upwards [e.open_target.mem_nhds d] with y d
   obtain ⟨A, b⟩ := (a y d).deriv; exact e.contDiffAt_symm d b (a y d).smoothNear.contDiffAt
 obtain ⟨A, b⟩ := (a y d).deriv; exact ⟨A.symm, e.hasFDerivAt_symm d b⟩

end RegularAt

namespace RegularEmbeddingOn
variable (h : RegularEmbeddingOn f K)
include h
lemma continuousOn : ContinuousOn f K :=
  fun x u => (h.regularAt x u).continuousAt.continuousWithinAt

lemma mono (a : U ⊆ K) : RegularEmbeddingOn f U := ⟨fun x b => h.regularAt x (a b), h.inj.mono a⟩

lemma comp (a : RegularEmbeddingOn g L) (m : MapsTo f K L) : RegularEmbeddingOn (g ∘ f) K :=
 ⟨fun x t => (h.regularAt x t).comp (a.regularAt _ (m t)), a.inj.comp h.inj m⟩

omit h
lemma of_equiv (A : E ≃L[ℝ] F) : RegularEmbeddingOn (A : E → F) K :=
  ⟨fun _ _ => RegularAt.of_equiv _, A.injective.injOn⟩

protected lemma id : RegularEmbeddingOn id K := of_equiv (ContinuousLinearEquiv.refl ℝ E)
include h
lemma prodMap {V} (a : RegularEmbeddingOn z V) : RegularEmbeddingOn (Prod.map f z) (K ×ˢ V) :=
  ⟨fun _ t => (h.regularAt _ t.1).prodMap (a.regularAt _ t.2), h.inj.prodMap a.inj⟩

variable [CompleteSpace E]

lemma isOpen_image (d : IsOpen K) : IsOpen (f '' K) := isOpen_iff_mem_nhds.mpr (by
 rintro x ⟨y, v, rfl⟩; exact (h.regularAt y v).image_mem (d.mem_nhds v))

lemma exists_open_extension (k : IsCompact K) :
    ∃ L : Set E, IsOpen L ∧ K ⊆ L ∧ RegularEmbeddingOn f L := by
 obtain ⟨u, a, b, c⟩ :=
   h.inj.exists_isOpen_superset k (fun x u => (h.regularAt x u).continuousAt) (fun x t => by
  obtain ⟨e, m, rfl⟩ := (h.regularAt x t).exists_openPartialHomeomorph; exact ⟨_, e.open_source.mem_nhds m, e.injOn⟩)
 exact ⟨u∩{x|RegularAt f x}, a.inter (isOpen_iff_mem_nhds.mpr (fun _ d=> (show RegularAt f _ from d).eventually_regularAt)),
   subset_inter b (fun _ y => h.regularAt _ y), fun _ h => h.2, c.mono inter_subset_left⟩

omit h in
theorem exists_openPartialHomeomorph {K : Set E} (h : RegularEmbeddingOn f K) (k : IsOpen K) :
    ∃ e : OpenPartialHomeomorph E F, e.source = K ∧ (⇑e) = f := by
 let e := h.inj.toPartialEquiv f K

 refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e h.continuousOn ?_ k, rfl, rfl⟩
 intro Z b
 change Set K at Z
 change IsOpen Z at b
 change IsOpen ((f ∘ (Subtype.val : K → E)) '' Z)
 rw [image_comp]
 exact (h.mono (fun y v => by obtain ⟨i, d, rfl⟩ := v; exact i.prop)).isOpen_image (k.isOpenMap_subtype_val _ b)

theorem exists_openPartialHomeomorph_nhds (k : IsCompact K) : ∃ e : OpenPartialHomeomorph E F,
    K ⊆ e.source ∧ RegularEmbeddingOn f e.source ∧ RegularEmbeddingOn (⇑e.symm) e.target ∧ (⇑e) =
      f := by
 obtain ⟨L, d, u, a⟩ := h.exists_open_extension k; obtain ⟨e, c, i⟩ := a.exists_openPartialHomeomorph d
 refine ⟨e, c.symm ▸ u, c.symm ▸ a, ⟨fun _ y => ?_, e.symm.injOn⟩, i⟩
 apply RegularAt.regularAt_symm (e := e) _ y; rw [i, c]; exact a.regularAt

end RegularEmbeddingOn

end

end OAI.Geometry.Manifold.LocalDiffeomorphism

namespace OAI.Geometry.Manifold.LocalDiffeomorphism

open Set Function Filter Metric _root_.Topology TopologicalSpace
open scoped NNReal ContDiff

noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set E}

structure AmbientDiffeo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toHomeo : E ≃ₜ E
  regularAt (x) : RegularAt (⇑toHomeo) x

namespace AmbientDiffeo

instance : CoeFun (AmbientDiffeo E) (fun _ => E→E) := ⟨fun f => f.toHomeo⟩

variable (a b : AmbientDiffeo E)

lemma regularEmbeddingOn (U : Set E) : RegularEmbeddingOn (⇑a) U :=
  ⟨fun x _ => a.regularAt x, a.toHomeo.injective.injOn⟩

def refl : AmbientDiffeo E := ⟨.refl _, fun _ => RegularAt.id⟩

def trans : AmbientDiffeo E :=
  ⟨a.toHomeo.trans b.toHomeo, fun x => (a.regularAt x).comp (b.regularAt _)⟩

/-- The map fixes every point outside some compact subset of `U`. -/
def SupportedIn (U : Set E) : Prop := ∃ K ⊆ U, IsCompact K ∧ ∀ x, x ∉ K → a x = x

lemma SupportedIn.fixes_compl (t : a.SupportedIn U) {x} (d : x ∉ U) : a x = x := by
 obtain ⟨k, b, _, p⟩ := t; exact p _ (fun x => d (b x))

variable {a b}

lemma SupportedIn.mono (t : a.SupportedIn U) (d : U ⊆ V) : a.SupportedIn V := by
 obtain ⟨k, w, x⟩ := t; exact ⟨k, w.trans d, x⟩

lemma SupportedIn.mem_iff (t : a.SupportedIn U) (x : E) : a x ∈ U ↔ x ∈ U := by
 constructor
 · intro v; by_contra h; exact h (by rwa [t.fixes_compl a h] at v)
 intro h; by_contra v; rw [show a x = x from a.toHomeo.injective (t.fixes_compl a v)] at v; exact v h

lemma SupportedIn.trans (x : a.SupportedIn U) (y : b.SupportedIn U) :
    (a.trans b).SupportedIn U := by
 obtain ⟨l, d, h, c⟩ := x; obtain ⟨k, m, v, w⟩ := y
 refine ⟨_, union_subset d m, h.union v, fun z q => ?_⟩
 change b (a z) = _
 rw [c z (mt Or.inl q), w z (mt Or.inr q)]

lemma supportedIn_refl : refl.SupportedIn U := ⟨∅, empty_subset _, isCompact_empty, fun _ _ => rfl⟩

variable [CompleteSpace E]

def symm (a : AmbientDiffeo E) : AmbientDiffeo E := ⟨a.toHomeo.symm, fun x =>
 RegularAt.regularAt_symm (e := a.toHomeo.toOpenPartialHomeomorph) (fun x _ => a.regularAt x) (mem_univ x)⟩

lemma SupportedIn.symm (t : a.SupportedIn U) : a.symm.SupportedIn U := by
 obtain ⟨k, u, v, w⟩ := t; exact ⟨k, u, v, fun x t => a.toHomeo.symm_apply_eq.mpr (w x t).symm⟩

lemma of_local_diffeos (v : E → E) (d : Continuous v) (b : Bijective v) (h : ∀x, RegularAt v x) :
    ∃ p : AmbientDiffeo E, ⇑p = v := by
 let e := Equiv.ofBijective v b
 have g := isOpenMap_iff_nhds_le.mpr (fun x => (h x).map_nhds.ge)
 exact ⟨⟨e.toHomeomorphOfContinuousOpen d g, h⟩, rfl⟩

/-- Adding a smooth vector field of Lipschitz constant less than one gives an ambient
diffeomorphism. -/
theorem exists_add_of_lipschitz [Nontrivial E] {V : E→E} (v : ContDiff ℝ ∞ V)
    {K : ℝ≥0} (w : LipschitzWith K V) (k : K < 1) : ∃ a : AmbientDiffeo E, ∀ x, a x = x+V x := by
 let A := ContinuousLinearEquiv.refl ℝ E
 let f (x : E) := x+V x
 have F : ApproximatesLinearOn f (A : E →L[ℝ] E) univ K := w.lipschitzOnWith |> fun t =>
   LipschitzOnWith.approximatesLinearOn (show LipschitzOnWith K (f-⇑(A : E→L[ℝ] E)) univ from
    (show f-⇑(A:E→L[ℝ] E)=V by ext; simp [f,A]).symm ▸ t)
 have x : K < ‖(A.symm : E→L[ℝ] E)‖₊⁻¹ := by
   change K < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹; simpa using k
 let L := F.toHomeomorph _ (Or.inr x)
 have W : ⇑L = f := rfl
 refine ⟨⟨L, ?_⟩, fun x => ?_⟩
 rotate_left; · exact congrFun W x
 intro x; rw [W]; unfold f; constructor
 · exact SmoothNear.of_contDiff (contDiff_id.add v)
 let q := fderiv ℝ V x
 have u : ‖q‖ < 1 := lt_of_le_of_lt (norm_fderiv_le_of_lipschitz ℝ w) k
 let X := Units.add (1 : (E →L[ℝ] E)ˣ) q (by simpa using u)
 exact ⟨ContinuousLinearEquiv.ofUnit X, (hasFDerivAt_id x).add
     ((v.differentiable (by simp)).differentiableAt.hasFDerivAt)⟩

theorem small_displacement [Nontrivial E] {V : E→E} (v : ContDiff ℝ ∞ V)
    (s : HasCompactSupport V) (u : tsupport V ⊆ U) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∃ b : AmbientDiffeo E, b.SupportedIn U ∧ ∀ x, b x = x+t • V x := by
 obtain ⟨k, w⟩ := ContDiff.lipschitzWith_of_hasCompactSupport s v (by simp)
 have e : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖₊*k < 1 :=
   (continuous_nnnorm.mul_const k).continuousAt.eventually_lt continuousAt_const (by simp)
 filter_upwards [e] with t e
 obtain ⟨b, v⟩ :=
   exists_add_of_lipschitz (E := E) (show ContDiff ℝ ∞ (fun x => t • V x) from contDiff_const.smul
       v)
   ((lipschitzWith_smul t).comp w) e
 exact ⟨b, ⟨_, u, s, fun x d => by rw [v, image_eq_zero_of_notMem_tsupport d]; simp⟩, v⟩

end AmbientDiffeo

end

end OAI.Geometry.Manifold.LocalDiffeomorphism

namespace OAI.Geometry.Manifold.LocalDiffeomorphism

open Set Function Filter Metric _root_.Topology TopologicalSpace
open scoped NNReal ContDiff

noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable (p : OpenPartialHomeomorph E F) (m : AmbientDiffeo E)

private def conjugate (x : F) : F := by classical exact if x ∈ p.target then p (m (p.symm x)) else x

variable {p m}

omit [CompleteSpace E] [NormedSpace ℝ F] [CompleteSpace F] in
private theorem conjugate_apply {x} (h : x ∈ p.source) : conjugate p m (p x) = p (m x) := by
 classical rw [conjugate, ite_eq_left (p.map_source h), p.left_inv h]

namespace AmbientDiffeo

theorem transport_support (d : RegularEmbeddingOn (⇑p) p.source) (s : m.SupportedIn p.source) :
    ∃ q : AmbientDiffeo F, q.SupportedIn p.target ∧ ∀ x ∈ p.source, q (p x) = p (m x) := by
 let f := conjugate p m; let g := conjugate p m.symm
 have a (m : AmbientDiffeo E) (s : m.SupportedIn p.source) :
     LeftInverse (conjugate p m.symm) (conjugate p m) := by
   classical intro x; by_cases h : x ∈ p.target
   · rw [← p.right_inv h, conjugate_apply (p.map_target h), conjugate_apply
         ((s.mem_iff _).mpr (p.map_target h)),
       show m.symm (m (p.symm x)) = p.symm x from m.toHomeo.symm_apply_apply _]
   simp [conjugate, h]
 have b : Bijective f := ⟨(a m s).injective, RightInverse.surjective (a m.symm s.symm)⟩
 have h (x) (w : x ∈ p.target) : RegularAt f x := by
   classical
   have h1 := RegularAt.regularAt_symm d.regularAt w
   refine RegularAt.congr (RegularAt.comp (RegularAt.comp h1 (m.regularAt _)) (d.regularAt _ ?_)) ?_
   · exact (s.mem_iff _).mpr (p.map_target w)
   filter_upwards [p.open_target.mem_nhds w] with y v; unfold f; rw [conjugate, ite_eq_left v]; rfl
 obtain ⟨K, u, j, w⟩ := s
 have c : ∀ x, x ∉ p '' K → f x = x := by
   classical intro x v; unfold f; rw [conjugate]; split_ifs with k
   · rw [w _ (fun w => v ⟨_, w, p.right_inv k⟩), p.right_inv k]
   rfl
 have y := j.image_of_continuousOn (d.continuousOn.mono u)
 have t x : RegularAt f x := by
   by_cases v : x ∈ p '' K
   · exact h x (image_mono u v |> fun g => by rwa [p.image_source_eq_target] at g)
   apply RegularAt.id.congr; filter_upwards [y.isClosed.compl_mem_nhds v] with x k; exact c _ k
 obtain ⟨q, a⟩ :=
   of_local_diffeos f (continuous_iff_continuousAt.mpr fun x => (t x).continuousAt) b t
 exact ⟨q, ⟨_, by rw [← p.image_source_eq_target]; exact image_mono u, y, fun x w => by rw [a, c x w]⟩,
    fun x v => (congrFun a _).trans (conjugate_apply v)⟩

end AmbientDiffeo

end

end OAI.Geometry.Manifold.LocalDiffeomorphism

namespace OAI.Geometry.Manifold.LocalDiffeomorphism

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold
open scoped NNReal ContDiff _root_.Manifold

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E}

theorem exists_cutoff (k : IsCompact K) (u : IsOpen U) (d : K ⊆ U) :
    ∃ b : E→ℝ, ContDiff ℝ ∞ b ∧ tsupport b ⊆ U ∧ HasCompactSupport b ∧
      (∀ᶠ x in 𝓝ˢ K, b x = 1) ∧ ∀x, b x ∈ Icc 0 1 := by
 obtain ⟨V, h, v, t, a⟩ := exists_open_between_and_isCompact_closure k u d
 obtain ⟨b, j, w, s⟩ :=
   exists_contMDiffMap_one_nhds_of_subset_interior (n:=⊤) 𝓘(ℝ, E) k.isClosed
     (h.interior_eq.symm ▸ v)
 have B : tsupport (⇑b) ⊆ closure V :=
   closure_mono fun x f => Classical.byContradiction (fun t => f (w x t))
 exact ⟨b, b.contMDiff.contDiff, B.trans t, a.of_isClosed_subset (isClosed_tsupport _) B, j, s⟩

namespace SmoothNear
variable {x : E} {f g : E→ F} {b : E→ℝ}

omit [FiniteDimensional ℝ E] in
lemma add (h : SmoothNear f x) (j : SmoothNear g x) : SmoothNear (fun x => f x+g x) x := by
  filter_upwards [h, j] with y h j; exact ContDiffAt.add h j

omit [FiniteDimensional ℝ E] in
lemma sub (h : SmoothNear f x) (j : SmoothNear g x) : SmoothNear (fun x => f x-g x) x := by
  filter_upwards [h, j] with y h j; exact ContDiffAt.sub h j

omit [FiniteDimensional ℝ E] in
lemma smul (h : SmoothNear b x) (j : SmoothNear g x) : SmoothNear (fun x => b x • g x) x := by
  filter_upwards [h, j] with y h j; exact ContDiffAt.smul h j

end SmoothNear

lemma extend_near_compact (k : IsCompact K) {g : E→F} (u : ∀x ∈ K, SmoothNear g x) :
    ∃ f, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝ˢ K] g := by
 obtain ⟨b,h,d,-,w,-⟩ := exists_cutoff k (U:={x| SmoothNear g x}) (isOpen_iff_mem_nhds.mpr (fun x h=> (show SmoothNear g x from h).eventually_smoothNear)) (fun x=> u x)
 refine ⟨fun x => b x • g x, SmoothNear.contDiff (fun x => ?_), w.mono (fun x e => by change b x • g x = _; rw [e, one_smul])⟩
 by_cases H : x ∈ tsupport b; exact (SmoothNear.of_contDiff h).smul (d H)
 apply (SmoothNear.of_contDiff (f := fun _ => (0 : F)) contDiff_const).congr; filter_upwards [(isClosed_tsupport b).compl_mem_nhds H] with t w; simp [image_eq_zero_of_notMem_tsupport w]

theorem extend_on_compact (k : IsCompact K) {f : E → F}
    (h : ∀ x ∈ K, ∃ g, SmoothNear g x ∧ g =ᶠ[𝓝[K] x] f) : ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f K := by
 classical
 choose g U xs hd w ox using show ∀ x : K, ∃ (g : E→F) (U : Set E),
    x.val ∈ U ∧ (∀z ∈ U, SmoothNear g z) ∧ EqOn g f (U∩K) ∧ IsOpen U from fun ⟨x, x'⟩ => by
      obtain ⟨g, d, H⟩ := h x x'; have B : ∀ᶠ y in 𝓝 x, SmoothNear g y ∧ (y ∈ K→g y = f y) := d.eventually_smoothNear.and
        (eventually_nhdsWithin_iff.mp H)
      obtain ⟨u, u', v, r⟩ := _root_.mem_nhds_iff.mp B; exact ⟨g, u, r, fun _ k => (u' k).1, fun _ l => (u' l.1).2 l.2, v⟩
 choose v p n y z using fun x : K => exists_open_between_and_isCompact_closure isCompact_singleton (ox x) (singleton_subset_iff.mpr (xs x))
 obtain ⟨r, H⟩ := k.elim_finite_subcover v p (fun x u => mem_iUnion.mpr ⟨⟨x, u⟩, n ⟨x, u⟩ rfl⟩)
 suffices a : ∀ i : Finset K, ∃ q : E→ F, ContDiff ℝ ∞ q ∧ ∀ t ∈ i, EqOn q f (v t ∩ K) by
   obtain ⟨q, w, a⟩ := a r; exact ⟨q, w, fun x t => by obtain ⟨f, m, b⟩ := mem_iUnion₂.mp (H t); exact a _ m ⟨b, t⟩⟩
 intro i; induction i using Finset.induction_on with
 | empty=> exact ⟨fun _=> 0,contDiff_const,by simp⟩
 | @insert x i d IH=>
   obtain ⟨q, a, B⟩ := IH
   obtain ⟨b, b', u, -, z0, -⟩ := exists_cutoff (z x) (ox x) (y x)
   refine ⟨fun e => q e+b e • (g x e-q e), ?_, ?_⟩
   · apply SmoothNear.contDiff; intro e; by_cases H : e ∈ tsupport b
     · exact (SmoothNear.of_contDiff a).add ((SmoothNear.of_contDiff b').smul
           ((hd x _ (u H)).sub (SmoothNear.of_contDiff a)))
     apply (SmoothNear.of_contDiff a).congr; filter_upwards [(isClosed_tsupport b).compl_mem_nhds H] with t w; simp [image_eq_zero_of_notMem_tsupport w]
   intro t l e k
   rcases Finset.mem_insert.mp l with rfl|l; · change q e+_=_; rw [z0.self_of_nhdsSet _ (subset_closure k.1),w _ ⟨y _ (subset_closure k.1),k.2⟩]; simp
   by_cases H : e ∈ tsupport b
   · change q e+_ = _; rw [w x ⟨u H, k.2⟩, B _ l k]; simp
   simp [image_eq_zero_of_notMem_tsupport H, B _ l k]

end

end OAI.Geometry.Manifold.LocalDiffeomorphism

namespace OAI.Geometry.Manifold.LocalDiffeomorphism

open Set Metric Filter _root_.Topology TopologicalSpace Function Module
open scoped NNReal ContDiff

noncomputable section
variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def LowDimensional (U : Set X) := dimH U < finrank ℝ X

namespace LowDimensional
variable {U V : Set X}

omit [FiniteDimensional ℝ X] in
lemma mono (h : LowDimensional V) (u : U ⊆ V) : LowDimensional U := lt_of_le_of_lt (dimH_mono u) h

omit [FiniteDimensional ℝ X] in
lemma union (h : LowDimensional V) (u : LowDimensional U) : LowDimensional (V∪ U) := by
  rw [LowDimensional, dimH_union]; exact max_lt h u

omit [FiniteDimensional ℝ X] in
lemma dense_compl (h : LowDimensional U) : Dense Uᶜ := dense_compl_of_dimH_lt_finrank h

omit [FiniteDimensional ℝ Y] in
lemma image {f : X → Y} (p : ∀ x ∈ U, ContDiffAt ℝ 1 f x) (n : finrank ℝ X < finrank ℝ Y) :
    LowDimensional (f '' U) := by
 have v : dimH (f '' U) ≤ _ := dimH_image_le_of_locally_lipschitzOn (fun x d => by
   obtain ⟨b, r, c, k⟩ := (p x d).exists_lipschitzOnWith; exact ⟨_, _, nhdsWithin_le_nhds c, k⟩ )
 apply lt_of_le_of_lt v; exact (le_trans (dimH_mono (subset_univ _)) (le_of_eq (Real.dimH_univ_eq_finrank X))).trans_lt (Nat.cast_lt.mpr n)

end LowDimensional

lemma lowDimensional_exceptional_params {U : Set X} {f : X → E} {a b : X→ℝ}
    (p : ∀x ∈ U, ContDiffAt ℝ 1 f x)
  (q : ∀x ∈ U, ContDiffAt ℝ 1 a x) (r : ∀x ∈ U, ContDiffAt ℝ 1 b x) (h : ∀ x ∈ U, a x ≠ 0 ∨ b x ≠ 0)
    (u : finrank ℝ X < finrank ℝ E) : LowDimensional {y : E × E | ∃ x∈U,f x=a x • y.1 + b x • y.2} := by
 let A := U \ a⁻¹' {0}; let B := U \ b⁻¹' {0}
 let F (z : X × E) := ( (a z.1)⁻¹ • (f z.1 - b z.1 • z.2), z.2)
 let G (z : X × E) := (z.2, (b z.1)⁻¹ • (f z.1-a z.1 • z.2))
 have t {x} (d : x ∈ A ×ˢ (univ : Set E)) : ContDiffAt ℝ 1 F x :=
   ((((q _ d.1.1).inv (show a x.1 ≠ 0 from d.1.2)).comp x contDiffAt_fst).smul (((p _ d.1.1).comp x contDiffAt_fst).sub
     (((r _ d.1.1).comp x contDiffAt_fst).smul contDiffAt_snd))).prodMk contDiffAt_snd
 have v {x} (d : x ∈ B ×ˢ (univ : Set E)) : ContDiffAt ℝ 1 G x := contDiffAt_snd.prodMk
   ((((r _ d.1.1).inv (show b x.1 ≠ 0 from d.1.2)).comp x contDiffAt_fst).smul (((p _ d.1.1).comp x contDiffAt_fst).sub
     (((q _ d.1.1).comp x contDiffAt_fst).smul contDiffAt_snd)))
 have a' : finrank ℝ (X×E) < finrank ℝ (E×E) := by simpa
 refine ((LowDimensional.image (@t) a').union (LowDimensional.image (@v) a')).mono (fun y h' => ?_); obtain ⟨x, k, t⟩ := h'
 rcases h _ k with w|w
 · exact Or.inl ⟨(x, y.2), ⟨⟨k, w⟩, mem_univ _⟩, by simp [F, t, inv_smul_smul₀ w]⟩
 exact Or.inr ⟨(x, y.1), ⟨⟨k, w⟩, mem_univ _⟩, by simp [G, t, inv_smul_smul₀ w]⟩

inductive FiniteCurveUnion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set E → Prop
| empty : FiniteCurveUnion E ∅
| image_curve (f : ℝ→ E) (K : Set ℝ) (k : IsCompact K) (w : ∀x∈K, SmoothNear f x) : FiniteCurveUnion E (f '' K)
| union {u v : Set E} : FiniteCurveUnion E u → FiniteCurveUnion E v → FiniteCurveUnion E (u ∪ v)

namespace FiniteCurveUnion
variable {U : Set X} (h : FiniteCurveUnion X U)

omit [FiniteDimensional ℝ X] in
lemma singleton (x : X) : FiniteCurveUnion X {x} := by
 have a : {x}= (fun y:ℝ=> x) '' {0} := by simp
 rw [a]; exact image_curve _ _ isCompact_singleton fun _ _ => SmoothNear.of_contDiff contDiff_const
include h
omit [FiniteDimensional ℝ X] in
lemma compact : IsCompact U := by induction h with
 | empty => exact isCompact_empty
 | image_curve f u a v=> exact a.image_of_continuousOn (fun x t=> (v x t).continuousAt.continuousWithinAt)
 | union x y a b=> exact a.union b

omit [FiniteDimensional ℝ X] in
lemma image (v : AmbientDiffeo X) : FiniteCurveUnion X (v '' U) := by
 induction h with
 | empty=> rw [image_empty]; exact empty
 | image_curve f u a c=> rw [← image_comp]; exact image_curve _ _ a (fun x p=> (c x p).comp (v.regularAt _).smoothNear)
 | union f g a b=> rw [image_union]; exact a.union b

end FiniteCurveUnion

end

end OAI.Geometry.Manifold.LocalDiffeomorphism

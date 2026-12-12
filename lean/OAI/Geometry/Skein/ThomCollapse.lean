import Mathlib.Topology.Compactification.OnePoint.Basic
import OAI.Geometry.Manifold.ProductCoordinates
import OAI.Geometry.Manifold.SupportedIsotopy
import OAI.Geometry.Skein.LasagnaModule

/-!
The local normal form of a collapse map identifies its zero fiber with a framed surface. Compactly
supported nullhomotopies can be combined on disjoint supports.
-/

/-! ## The separating collar -/

namespace OAI.Geometry.Skein.ThomCollapse

open scoped _root_.Topology ContDiff _root_.Manifold Function
open TopologicalSpace Set Function Filter Manifold.PartialDiffeomorph
noncomputable section

variable (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace AmbientSpace X] [ChartedSpace Manifold.SupportedIsotopy.SeamSpace Y]

/-- Time first, then Y. Use product charts. -/
abbrev CollarChart :=
  @Manifold.SmoothPartialEquiv (ℝ × Manifold.SupportedIsotopy.SeamSpace) AmbientSpace
    (ℝ × Y) X _ _ _ _ _
    (prodChartedSpace ℝ ℝ Manifold.SupportedIsotopy.SeamSpace Y) _ _

abbrev collarInterval : Set ℝ := Ioo (-8) 8

structure SeparatingCollar where
  /-- Open interior of Z. -/
  positiveSide : Opens X
  /-- Open interior of O. -/
  negativeSide : Opens X
  disjoint : Disjoint (positiveSide : Set X) (negativeSide : Set X)
  collar : CollarChart X Y
  subset_source : collarInterval ×ˢ (univ : Set Y) ⊆ collar.source
  seam : range (fun y : Y => collar (0, y)) = ((positiveSide : Set X) ∪ negativeSide)ᶜ
  plus {t} (h : t ∈ collarInterval) (p : 0 < t) (y : Y) : collar (t, y) ∈ positiveSide
  minus {t} (h : t ∈ collarInterval) (p : t < 0) (y : Y) : collar (t, y) ∈ negativeSide

variable {X Y}

local instance (priority := low) : ChartedSpace (ℝ × Manifold.SupportedIsotopy.SeamSpace) (ℝ × Y) :=
  prodChartedSpace ℝ ℝ Manifold.SupportedIsotopy.SeamSpace Y

namespace SeparatingCollar

variable (S : SeparatingCollar X Y)

lemma mem_source {t : ℝ} (y : Y) (h : t ∈ collarInterval) : (t, y) ∈ S.collar.source :=
  S.subset_source ⟨h, mem_univ _⟩

def positiveBand : Opens X :=
  let A : Set (ℝ × Y) := Ioo 0 6 ×ˢ univ
  have h : A ⊆ S.collar.source := by
    rintro ⟨s, y⟩ ⟨⟨hs, hs'⟩, _⟩
    exact S.mem_source y ⟨lt_trans (by norm_num) hs, lt_trans hs' (by norm_num)⟩
  ⟨S.collar '' A, S.collar.isOpen_image (isOpen_Ioo.prod isOpen_univ) h⟩

lemma positiveBand_mem {x : X} :
    x ∈ S.positiveBand ↔ ∃ s ∈ Ioo (0 : ℝ) 6, ∃ y : Y, S.collar (s, y) = x := by
  change x ∈ S.collar '' _ ↔ _
  constructor
  · rintro ⟨⟨s, y⟩, ⟨hs, _⟩, h⟩; exact ⟨_, hs, y, h⟩
  rintro ⟨s, hs, y, h⟩; exact ⟨_, ⟨hs, mem_univ _⟩, h⟩

variable [Nonempty Y]

lemma positiveBand_nonempty : Nonempty S.positiveBand :=
  ⟨⟨_, S.positiveBand_mem.mpr ⟨1, by norm_num, Classical.arbitrary Y, rfl⟩⟩⟩

end SeparatingCollar

end

end OAI.Geometry.Skein.ThomCollapse

/-! ## Ordinary representatives in the empty-boundary, no-input-balls case -/

namespace OAI.Geometry.Skein.ThomCollapse

open scoped _root_.Topology ContDiff _root_.Manifold Function
open TopologicalSpace Set Function Filter Manifold.PartialDiffeomorph
noncomputable section

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [ChartedSpace AmbientSpace X] [ChartedSpace AmbientSpace Y] [ChartedSpace AmbientSpace W]
  {H : BallOperations}

@[ext] structure CompactSurface (X : Type) [TopologicalSpace X] [ChartedSpace AmbientSpace X] where
  sheet : FramedSubmanifold AmbientSpace X 2
  compact : IsCompact sheet.support

namespace CompactSurface

open Diagram Filling LasagnaModule

variable (s : CompactSurface X)

def empty (X : Type) [TopologicalSpace X] [ChartedSpace AmbientSpace X] : CompactSurface X :=
  ⟨FramedSubmanifold.empty _ _ _, isCompact_empty⟩

abbrev support (s : CompactSurface X) := s.sheet.support

variable (e : Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace X Y) (h : s.support ⊆ e.source)

variable [T2Space X] (a b : CompactSurface X)

private def select (s : Bool) : CompactSurface X := if s then a else b

omit [T2Space X] in
private lemma pairwise_disjoint (h : Disjoint a.support b.support) :
    Pairwise (Disjoint on fun i : Bool => (select a b i).support) := by
  intro i j hne
  cases i <;> cases j <;> simp [onFun, select] at hne ⊢
  · exact h.symm
  exact h

/-- Disjoint placement with compatible supports. -/
def union (h : Disjoint a.support b.support) : CompactSurface X where
  sheet := FramedSubmanifold.union (d := 2) (fun i => (select a b i).sheet) (fun i => (select a b i).compact.isClosed)
    (pairwise_disjoint a b h)
  compact := by rw [FramedSubmanifold.union_support]; exact isCompact_iUnion fun i => (select a b i).compact

@[simp] lemma support_union (h) : (union a b h).support = a.support ∪ b.support := by
  ext x
  simp [support, union, FramedSubmanifold.union_support, select, or_comm]

lemma frame_left (h) {x : X} (hx : x ∈ a.support) :
    (union a b h).sheet.frame x = a.sheet.frame x := by
  change _ = (select a b true).sheet.frame x
  exact FramedSubmanifold.union_frame _ (fun i => (select a b i).compact.isClosed)
    (pairwise_disjoint a b h)
    (i := true) hx

lemma frame_right (h) {x : X} (hx : x ∈ b.support) :
    (union a b h).sheet.frame x = b.sheet.frame x := by
  change _ = (select a b false).sheet.frame x
  exact FramedSubmanifold.union_frame _ (fun i => (select a b i).compact.isClosed)
    (pairwise_disjoint a b h)
    (i := false) (show x ∈ (select a b false).sheet.support by simpa [support, select] using hx)

end CompactSurface

end

end OAI.Geometry.Skein.ThomCollapse

/-! ## Compactly supported paths of maps (relative to empty boundary data) -/

namespace OAI.Geometry.Skein.ThomCollapse

open scoped unitInterval _root_.Manifold _root_.Topology ContDiff
open Function Filter Set TopologicalSpace Manifold.PartialDiffeomorph
noncomputable section

variable {X Y W A B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [TopologicalSpace A] [TopologicalSpace B] {base : A}

/-- Nullhomotopy in the direction constant to cocycle, with support control. -/
@[ext] structure CompactHomotopy (X : Type) [TopologicalSpace X] (base : A) where
  run : C(unitInterval × X, A)
  starts (x : X) : run (0, x) = base
  compact : IsCompact (closure {x | ∃ t : unitInterval, run (t,x) ≠ base})

namespace CompactHomotopy

variable (T : CompactHomotopy X base)

def support : Set X := closure {x | ∃ t : unitInterval, T.run (t,x) ≠ base}

lemma closed : IsClosed T.support := isClosed_closure

lemma eq_base_off_support {x : X} (h : x ∉ T.support) (t) : T.run (t, x) = base := by
  by_contra hc
  exact h (subset_closure ⟨t, hc⟩)

def constant (X : Type) [TopologicalSpace X] (base : A) : CompactHomotopy X base where
  run := ContinuousMap.const _ base
  starts _ := rfl
  compact := by simp

@[simp] lemma constant_support : (constant X base).support = ∅ := by simp [constant, support]

def endpoint : C(X, A) := ⟨fun x => T.run (1, x), T.run.continuous.comp
  (continuous_const.prodMk continuous_id)⟩

variable (g : C(A, B))

section Charts
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [ChartedSpace E X] [ChartedSpace F Y] [ChartedSpace G W]
  (c : Manifold.SmoothPartialEquiv E F X Y) (h : T.support ⊆ c.source)

open Classical in
def pushMap (p : unitInterval × Y) : A :=
  if p.2 ∈ c.target then T.run (p.1, c.symm p.2) else base

lemma pushMap_inside (t) {y} (hx : y ∈ c.target) : T.pushMap c (t, y) = T.run (t, c.symm y) :=
  ite_eq_left hx

lemma pushMap_apply (t) {x} (hx : x ∈ c.source) : T.pushMap c (t, c x) = T.run (t, x) := by
  rw [T.pushMap_inside c t (c.mem_target hx), c.symm_apply_apply hx]

lemma pushMap_outside (t) {y} (hx : y ∉ c '' T.support) : T.pushMap c (t, y) = base := by
  unfold pushMap; split <;> rename_i he
  · exact T.eq_base_off_support (fun hn => hx ⟨_, hn, c.apply_symm_apply he⟩) _
  rfl

include h in
lemma isClosed_image_support [T2Space Y] : IsClosed (c '' T.support) :=
  (T.compact.image_of_continuousOn ((continuousOn c).mono h)).isClosed

variable [T2Space Y]

/-- Extend in a chart using the constant basepoint. -/
def pushforward : CompactHomotopy Y base := by
  refine ⟨⟨T.pushMap c, ?_⟩, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    rintro ⟨t, y⟩
    by_cases hc : y ∈ c.target
    · refine (T.run.continuousAt (x := (t, c.symm y)) |>.comp
        (x := (t, y)) (continuousAt_fst.prodMk ((c.symm.continuousAt hc).comp
          (f := Prod.snd) continuousAt_snd))).congr ?_
      filter_upwards [(continuousAt_snd (p := (t, y))).eventually
        (c.open_target.mem_nhds hc)] with p hp
      exact (T.pushMap_inside _ _ hp).symm
    have hg : y ∈ (c '' T.support)ᶜ := fun ⟨u, hu, he⟩ => hc (he ▸ c.mem_target (h hu))
    apply ContinuousAt.congr (f := fun _ => base) continuousAt_const
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually
      ((T.isClosed_image_support c h).isOpen_compl.mem_nhds hg)] with p hp
    exact (T.pushMap_outside _ _ hp).symm
  · intro y
    change T.pushMap c _ = base
    unfold pushMap; split
    · exact T.starts _
    rfl
  refine (T.compact.image_of_continuousOn ((continuousOn c).mono h)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ (T.isClosed_image_support c h))
  rintro y ⟨t, ht⟩
  by_contra hn
  exact ht (T.pushMap_outside _ _ hn)

lemma pushforward_support : (T.pushforward c h).support ⊆ c '' T.support := by
  refine closure_minimal ?_ (T.isClosed_image_support c h)
  rintro y ⟨t, ht⟩; by_contra hn
  exact ht (T.pushMap_outside _ _ hn)

lemma pushforward_target : (T.pushforward c h).support ⊆ c.target :=
  (T.pushforward_support _ h).trans (by
  rintro _ ⟨x, hx, rfl⟩; exact c.mem_target (h hx))

lemma pushforward_at {x} (hx : x ∈ c.source) (t) :
    (T.pushforward c h).run (t, c x) = T.run (t, x) := T.pushMap_apply c t hx

lemma pushforward_off {x} (hx : x ∉ c.target) (t) : (T.pushforward c h).run (t, x) = base :=
  (T.pushforward c h).eq_base_off_support (fun hi => hx (T.pushforward_target _ _ hi)) t

end Charts

variable (W : CompactHomotopy X base) (h : Disjoint T.support W.support)

open Classical in
def piecewiseMap (u : unitInterval × X) := if u.2 ∈ T.support then T.run u else W.run u

lemma piecewiseMap_left (u : unitInterval × X) (h : u.2 ∈ T.support) :
    T.piecewiseMap W u = T.run u :=
  ite_eq_left h

lemma piecewiseMap_right (u : unitInterval × X) (h : u.2 ∉ T.support) :
    T.piecewiseMap W u = W.run u :=
  ite_eq_right h

def disjointUnion : CompactHomotopy X base := by
  refine ⟨⟨T.piecewiseMap W, ?_⟩, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    rintro ⟨t, y⟩
    by_cases he : y ∈ T.support
    · apply (T.run.continuousAt _).congr
      have hw : y ∉ W.support := Set.disjoint_left.mp h he
      filter_upwards [(continuousAt_snd (p := (t, y))).eventually
        (W.closed.isOpen_compl.mem_nhds hw)] with ⟨r, z⟩ hz
      by_cases ha : z ∈ T.support
      · exact (T.piecewiseMap_left W _ ha).symm
      exact (T.eq_base_off_support ha r).trans ((W.eq_base_off_support hz r).symm.trans
          (T.piecewiseMap_right W _ ha).symm)
    apply (W.run.continuousAt _).congr
    filter_upwards [(continuousAt_snd (p := (t, y))).eventually
      (T.closed.isOpen_compl.mem_nhds he)] with ⟨r, z⟩ hz
    exact (T.piecewiseMap_right W _ hz).symm
  · intro x; change T.piecewiseMap _ _ = _; unfold piecewiseMap
    split <;> simp [starts]
  refine (T.compact.union W.compact).of_isClosed_subset isClosed_closure (closure_minimal ?_
    (T.closed.union W.closed))
  rintro x ⟨t, ht⟩; by_cases hu : x ∈ T.support
  · exact Or.inl hu
  right
  exact subset_closure (show x ∈ {u | ∃ t : unitInterval, W.run (t,u) ≠ base} from
    ⟨_, fun he => ht ((T.piecewiseMap_right W _ hu).trans he)⟩)

lemma disjointUnion_left {x : X} (hx : x ∈ T.support) (t) :
    (T.disjointUnion W h).run (t, x) = T.run (t, x) := T.piecewiseMap_left W _ hx

lemma disjointUnion_right {x : X} (hx : x ∉ T.support) (t) :
    (T.disjointUnion W h).run (t, x) = W.run (t, x) := T.piecewiseMap_right W _ hx

lemma disjointUnion_left' {x : X} (hx : x ∉ W.support) (t) :
    (T.disjointUnion W h).run (t, x) = T.run (t, x) := by
  by_cases hy : x ∈ T.support
  · exact T.disjointUnion_left W h hy t
  rw [T.disjointUnion_right W h hy, W.eq_base_off_support hx, T.eq_base_off_support hy]

end CompactHomotopy

end

end OAI.Geometry.Skein.ThomCollapse

/-!
## Compatible lifts for ordinary pictures

We work before imposing relations.
-/

namespace OAI.Geometry.Skein.ThomCollapse

open scoped unitInterval _root_.Topology _root_.Manifold ContDiff
open Function Filter Set TopologicalSpace Manifold.PartialDiffeomorph
noncomputable section

abbrev ThomSphere := OnePoint (Euclidean 2)

abbrev infinity : ThomSphere := OnePoint.infty

abbrev origin : ThomSphere := ↑(0 : Euclidean 2)

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

section Stamp
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [ChartedSpace E X] [ChartedSpace F Y]

structure RepresentsSurface (m : FramedSubmanifold E X 2) (p : X → ThomSphere) : Prop where
  fiber_eq (x : X) : p x = origin ↔ x ∈ m.support
  exists_normal_coordinates {x : X} (hx : x ∈ m.support) :
    ∃ (a : Manifold.SmoothPartialEquiv E (SliceModel 2) X (SliceModel 2)) (D : Euclidean 2 ≃L[ℝ] Euclidean 2),
      x ∈ a.source ∧ (∀ᶠ y in 𝓝 x, p y = ((a y).2 : ThomSphere)) ∧
      0 < D.toContinuousLinearMap.det ∧ m.frame x =
        D.toContinuousLinearMap.comp ((normalProjection 2).comp (a.tangent x))

end Stamp

variable [ChartedSpace AmbientSpace X] [ChartedSpace AmbientSpace Y] [ChartedSpace AmbientSpace W]

/-- An ordinary no-ball representative, with a trivialization of its cycle class exhibited with
a sphere-valued Thom map. -/
@[ext] structure NullSurface (X : Type) [TopologicalSpace X] [ChartedSpace AmbientSpace X] where
  surface : CompactSurface X
  nullHomotopy : CompactHomotopy X infinity
  representsSurface : RepresentsSurface surface.sheet nullHomotopy.endpoint

namespace NullSurface

variable (P : NullSurface X)

lemma support_sub : P.surface.support ⊆ P.nullHomotopy.support := by
  intro x hx
  apply subset_closure
  exact ⟨1, fun h => OnePoint.coe_ne_infty (0 : Euclidean 2)
    (((P.representsSurface.fiber_eq x).mpr hx).symm.trans h)⟩

def empty (X : Type) [TopologicalSpace X] [ChartedSpace AmbientSpace X] : NullSurface X where
  surface := CompactSurface.empty X
  nullHomotopy := CompactHomotopy.constant X infinity
  representsSurface := ⟨fun _ => iff_of_false (OnePoint.infty_ne_coe _) (fun h => h), fun h => (Set.notMem_empty _ h).elim⟩

variable [T2Space X]

variable (Q : NullSurface X) (h : Disjoint P.nullHomotopy.support Q.nullHomotopy.support)

/-- Union in exactly disjoint placement. -/
def disjointUnion : NullSurface X := by
  let k := h.mono P.support_sub Q.support_sub
  refine ⟨P.surface.union Q.surface k, P.nullHomotopy.disjointUnion Q.nullHomotopy h, ?_⟩
  constructor
  · intro x
    change _ ↔ x ∈ (P.surface.union Q.surface k).support
    rw [CompactSurface.support_union]
    by_cases he : x ∈ P.nullHomotopy.support
    · have hr : x ∉ Q.surface.support := fun hn => Set.disjoint_left.mp h he (Q.support_sub hn)
      change (P.nullHomotopy.disjointUnion Q.nullHomotopy h).run (1, x) = origin ↔ _
      rw [CompactHomotopy.disjointUnion_left _ _ _ he]
      change P.nullHomotopy.endpoint x = origin ↔ _
      rw [P.representsSurface.fiber_eq]
      exact ⟨fun h => Or.inl h, fun u => u.resolve_right hr⟩
    change (P.nullHomotopy.disjointUnion Q.nullHomotopy h).run (1, x) = origin ↔ _
    rw [CompactHomotopy.disjointUnion_right _ _ _ he]
    change Q.nullHomotopy.endpoint x = origin ↔ _
    rw [Q.representsSurface.fiber_eq]
    exact ⟨fun h => Or.inr h, fun u => u.resolve_left (fun h => he (P.support_sub h))⟩
  intro x hx
  change x ∈ (P.surface.union Q.surface k).support at hx; rw [CompactSurface.support_union] at hx
  rcases hx with hx|hx
  · obtain ⟨a, D, ha, hf, hd, hfr⟩ := P.representsSurface.exists_normal_coordinates hx
    have he : x ∉ Q.nullHomotopy.support := Set.disjoint_left.mp h (P.support_sub hx)
    refine ⟨a, D, ha, ?_, hd, (CompactSurface.frame_left _ _ _ hx).trans hfr⟩
    filter_upwards [hf, Q.nullHomotopy.closed.isOpen_compl.mem_nhds he] with y hy hy'
    exact (P.nullHomotopy.disjointUnion_left' _ h hy' _).trans hy
  obtain ⟨a, D, ha, hf, hd, hfr⟩ := Q.representsSurface.exists_normal_coordinates hx
  have he : x ∉ P.nullHomotopy.support := Set.disjoint_right.mp h (Q.support_sub hx)
  refine ⟨a, D, ha, ?_, hd, (CompactSurface.frame_right _ _ _ hx).trans hfr⟩
  filter_upwards [hf, P.nullHomotopy.closed.isOpen_compl.mem_nhds he] with y hy hy'
  exact (P.nullHomotopy.disjointUnion_right _ h hy' _).trans hy

end NullSurface

end

end OAI.Geometry.Skein.ThomCollapse

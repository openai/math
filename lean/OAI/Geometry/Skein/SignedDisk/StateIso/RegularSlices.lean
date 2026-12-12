import OAI.Geometry.Skein.SignedDisk.StateIso.DiagonalChanges

/-!
Restricting the conormal field to a regular movie slice recovers its tangle support.
-/

/-! ## Sharp times inside the cylinder -/

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter
open Function hiding support
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Projection

attribute [local irreducible] unscaledCoords timeDiffeo base cylinderToEuclidean cylinderToBall
  scaledDiffeo

lemma back_square {k m n l} {A : OpenManifold k} {B : OpenManifold m} {C : OpenManifold n}
    {D : OpenManifold l}
    {f : A.X → B.X} {g : B.X → D.X} {p : A.X → C.X} {q : C.X → D.X} {x}
    (hf : SmoothAt A B f x) (hg : SmoothAt B D g (f x))
    (hp : SmoothAt A C p x) (hq : SmoothAt C D q (p x))
    (eq : g ∘ f =ᶠ[𝓝 x] q ∘ p) (w : TangleCategory.Frame D) :
    pullFrame A f (pullFrame B g w) x = pullFrame A p (pullFrame C q w) x := by
  rw [hf.pullFrame_comp hg, hp.pullFrame_comp hq, pullFrame_germ _ eq]

def pushFrame (B : TangleCategory.Frame BoxInterior) : TangleCategory.Frame TangleSpace :=
  extendFrame BoxInterior TangleSpace boxCoords univ B 0

lemma pushFrame_eq (B : TangleCategory.Frame BoxInterior) :
    pullFrame BoxInterior boxCoords (pushFrame B) = B :=
  funext fun x => (boxCoords_here x).extendFrame_eq TangleCategory.boxChart.inj.injOn
    (mem_univ _) B _

lemma pushFrame_off {v} (B : TangleCategory.Frame BoxInterior) (m : v ∉ range boxCoords) :
    pushFrame B v = 0 :=
  extendFrame_off (fun i => m (image_subset_range _ _ i))

lemma pushFrame_supp (B : TangleCategory.Frame BoxInterior) :
    support (pushFrame B) ⊆ range boxCoords :=
  fun _ m => by_contradiction fun i => m (pushFrame_off B i)

lemma pushFrame_same (B : TangleCategory.Frame BoxInterior) (x) :
    x ∈ support B ↔ boxCoords x ∈ support (pushFrame B) :=
  (boxCoords_here x).same (congrFun (pushFrame_eq B) x)

lemma pushFrame_id {B : TangleCategory.Frame BoxInterior} {C : TangleCategory.Frame TangleSpace}
    (h : pullFrame BoxInterior boxCoords C = B) (m : support C ⊆ range boxCoords) :
    pushFrame B = C := by
  funext v
  by_cases i : v ∈ range boxCoords
  · obtain ⟨x, rfl⟩ := i
    exact (boxCoords_here x).cancel.mp (congrFun ((pushFrame_eq B).trans h.symm) x)
  · exact (pushFrame_off B i).trans (not_not.mp (fun k => i (m k))).symm

variable {u : GenericLink} {a : ClosedTangle}

lemma PresentsLink.picture (h : PresentsLink a u) :
    pushFrame a.w = linkFrame u :=
  pushFrame_id h.exact (by rw [linkFrame_supp]; exact h.covers)

lemma boxCoords_leaf (u : GenericLink) :
    framedLink (linkFrame u) = u.curve :=
  congrArg₂ FramedCurve.mk (linkFrame_supp u)
    (funext fun _ => ContinuousLinearMap.ext fun _ => planeEquiv.symm_apply_apply _)

lemma linkFrame_sharp (u : GenericLink) : SharpProjection (linkFrame u) := by
  rw [SharpProjection, boxCoords_leaf]
  exact u.generic

lemma PresentsLink.sharp (h : PresentsLink a u) : SharpProjection (pushFrame a.w) := by
  rw [h.picture]
  exact linkFrame_sharp u

abbrev timeEmbedding (t : OpenUnit) (x : BoxPoints) : CylinderPoints := (x, t)

lemma timeEmbedding_smooth (t x) : SmoothAt BoxInterior SmoothCylinder (timeEmbedding t) x :=
  smoothAt_id.pair (smoothAt_const _)

def slice (w : TangleCategory.Frame SmoothCylinder) (t : OpenUnit) :
    TangleCategory.Frame BoxInterior :=
  pullFrame BoxInterior (timeEmbedding t) w

structure SharpSlice (w : TangleCategory.Frame SmoothCylinder) (t : OpenUnit) : Prop where
  hits {x} : (x, t) ∈ support w → x ∈ support (slice w t)
  sharp : SharpProjection (pushFrame (slice w t))

def InitiallyZero (w : TangleCategory.Frame SmoothCylinder) (d : OpenUnit) :=
  ∀ x t, t ≤ d → w (x, t) = 0

variable {w w' : TangleCategory.Frame SmoothCylinder} {t : OpenUnit}

lemma slice_square {f : CylinderPoints → CylinderPoints} {p : BoxPoints → BoxPoints} {t'}
    (sq : f ∘ timeEmbedding t = timeEmbedding t' ∘ p)
    (hf : ∀ x, SmoothAt SmoothCylinder SmoothCylinder f x)
    (hp : ∀ x, SmoothAt BoxInterior BoxInterior p x)
    (eq : pullFrame SmoothCylinder f w' = w) :
    pullFrame BoxInterior p (slice w' t') = slice w t := by
  rw [← eq]
  exact funext fun x => (back_square (timeEmbedding_smooth _ _) (hf _) (hp _)
      (timeEmbedding_smooth _ _)
    (.of_eq sq) _).symm

def AllSlicesSharp (w : TangleCategory.Frame SmoothCylinder) := ∀ t, SharpSlice w t

lemma SharpSlice.retime (k : SharpSlice w t) {f : OpenUnit → OpenUnit}
    (hf : ∀ x, LocalDiffeoAt SmoothCylinder SmoothCylinder (Prod.map id f) x)
    (eq : pullFrame SmoothCylinder (Prod.map id f) w' = w) : SharpSlice w' (f t) := by
  have e : slice w' (f t) = slice w t := (pullFrame_id _).symm.trans
    (slice_square rfl (fun _ => (hf _).smoothAt) (fun _ => smoothAt_id) eq)
  constructor
  · rw [e]
    exact fun {_} m => k.hits (((hf _).same (congrFun eq _)).mpr m)
  · rw [e]
    exact k.sharp

lemma product_sharpSlice {B : TangleCategory.Frame BoxInterior} (h : SharpProjection (pushFrame B))
    (cut : ∀ x, w (x, t) = pullFrame SmoothCylinder Prod.fst B (x, t)) :
    SharpSlice w t := by
  have e : slice w t = B :=
    funext fun x => (pullFrame_mono (cut x)).trans
      (((timeEmbedding_smooth t x).pullFrame_comp (smoothAt_fst (A := BoxInterior) (B := openUnitInterval)) B).trans (congrFun (pullFrame_id B) x))
  constructor
  · rw [e]
    exact fun {x} m z => m ((cut x).trans (pullFrame_mono (b' := 0) z))
  · rwa [e]

lemma sharpSlice_of_zero (h : ∀ x, w (x, t) = 0) : SharpSlice w t := by
  apply product_sharpSlice (B := 0) _ h
  have e : pushFrame 0 = 0 := pushFrame_id rfl (fun _ n => (n rfl).elim)
  rw [e]
  exact fun _ => sharp_off_support (fun _ n => n rfl)

abbrev lowMap : CylinderPoints → CylinderPoints := Prod.map id lower

abbrev upMap : CylinderPoints → CylinderPoints := Prod.map id upper

lemma low_here (x) : LocalDiffeoAt SmoothCylinder SmoothCylinder lowMap x := low_positive.regular x

lemma up_here (x) : LocalDiffeoAt SmoothCylinder SmoothCylinder upMap x :=
  (localDiffeoAt_id (A := BoxInterior) (x := x.1)).prod
    (show LocalDiffeoAt openUnitInterval openUnitInterval upper
        x.2 from ExoticSphere.SurfaceDegree.upper_pos.1.regular x.2)

abbrev half : OpenUnit := ⟨1/2, by norm_num⟩

lemma lower_range : range lower = Iio half := ExoticSphere.SurfaceDegree.range_lower_upper.1

lemma upper_range : range upper = Ioi half := ExoticSphere.SurfaceDegree.range_lower_upper.2

lemma halve (t : OpenUnit) : t ∈ range lower ∨ t = half ∨ t ∈ range upper := by
  rw [lower_range, upper_range]
  exact lt_trichotomy t half

lemma lower_strict : StrictMono lower := by
  intro x y h
  exact div_lt_div_of_pos_right (show x.val < y.val from h) (by norm_num : (0 : ℝ) < 2)

abbrev product (a : ClosedTangle) : TangleCategory.Frame SmoothCylinder :=
  pullFrame SmoothCylinder Prod.fst (a.w : TangleCategory.Frame BoxInterior)

lemma PresentsLink.product (h : PresentsLink a u) : AllSlicesSharp (product a) :=
  fun _ => product_sharpSlice h.sharp (fun _ => rfl)

structure IsTemporalStack (a : ClosedTangle) (w' w z : TangleCategory.Frame SmoothCylinder) :
    Prop where
  low : pullFrame SmoothCylinder lowMap z = w
  up : pullFrame SmoothCylinder upMap z = w'
  middle (x) : z (x, half) = product a (x, half)

lemma isTemporalStack {K : BallOperations} {a₀ a₁ : ClosedTangle} {r : Films K a a₁}
    {s : Films K a₀ a} {t : Films K a₀ a₁} (h : Join r s t) :
    IsTemporalStack a r.val.w s.val.w t.val.w :=
  ⟨h.1, h.2.1, fun x => (h.2.2.1 x).trans
    (pullFrame_fst (B := openUnitInterval) (A := BoxInterior) a.w (x, half)).symm⟩

namespace IsTemporalStack
variable {z : TangleCategory.Frame SmoothCylinder} (p : IsTemporalStack a w' w z)
include p

lemma unique {z'} (q : IsTemporalStack a w' w z') : z = z' := by
  funext ⟨x, t⟩
  rcases halve t with ⟨⟨y,rfl⟩⟩ | (rfl | ⟨y,rfl⟩)
  · exact (low_here (x, y)).cancel.mp (congrFun (p.low.trans q.low.symm) _)
  · exact (p.middle x).trans (q.middle x).symm
  · exact (up_here (x, y)).cancel.mp (congrFun (p.up.trans q.up.symm) _)

lemma low_sharpSlice (k : SharpSlice w t) : SharpSlice z (lower t) := k.retime low_here p.low

lemma up_sharpSlice (k : SharpSlice w' t) : SharpSlice z (upper t) := k.retime up_here p.up

lemma seam (h : PresentsLink a u) : SharpSlice z half := product_sharpSlice h.sharp p.middle

lemma allSlicesSharp (h : PresentsLink a u) (b : AllSlicesSharp w) (b' : AllSlicesSharp w') :
    AllSlicesSharp z := by
  intro t
  rcases halve t with ⟨⟨y,rfl⟩⟩ | (rfl | ⟨y,rfl⟩)
  · exact p.low_sharpSlice (b y)
  · exact p.seam h
  · exact p.up_sharpSlice (b' y)

lemma initiallyZero (h : InitiallyZero w t) : InitiallyZero z (lower t) := by
  intro x y i
  have lt : lower t ∈ Iio half := lower_range ▸ mem_range_self _
  obtain ⟨s, rfl⟩ : y ∈ range lower := lower_range.symm ▸ (i.trans_lt lt)
  exact (low_here (x, s)).cancel (b' := 0) |>.mp
    ((congrFun p.low _).trans (h _ _ (lower_strict.le_iff_le.mp i)))

end IsTemporalStack

def wall (Z : TangleCategory.Frame MovieSpace) : FramedSurface :=
  ⟨support Z, fun p => planeEquiv.symm.toContinuousLinearMap ∘L Z p⟩

def slab (Z : TangleCategory.Frame MovieSpace) (s : ℝ) : TangleCategory.Frame TangleSpace :=
  pullFrame TangleSpace (Prod.mk s) Z

lemma ins_smooth (s x) : SmoothAt TangleSpace MovieSpace (Prod.mk s) x :=
  (smoothAt_self_iff _ _ _ _).mpr (.of_forall fun _ =>
    contDiffAt_const.prodMk contDiffAt_id)

lemma leaf_eq (Z : TangleCategory.Frame MovieSpace) (s : ℝ)
    (h : ∀ v, (s, v) ∈ support Z → v ∈ support (slab Z s)) :
    (wall Z).slice s = framedLink (slab Z s) := by
  have e : {v | (s,v) ∈ support Z} = support (slab Z s) :=
    Set.ext fun v => ⟨h v, fun m z => m (pullFrame_mono (b' := 0) z)⟩
  refine congrArg₂ FramedCurve.mk e (funext fun v => ?_)
  have d : derivAt TangleSpace MovieSpace (Prod.mk s) v = ContinuousLinearMap.inr ℝ ℝ Projection.Space :=
    (d_self TangleSpace.atlas.dim MovieSpace.atlas.dim _ _).trans
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id v)).fderiv
  change _ = Projection.planeEquiv.symm.toContinuousLinearMap ∘L
    Z (s, v) ∘L derivAt TangleSpace MovieSpace (Prod.mk s) v
  rw [d]
  rfl

def magnify (m : ℝ) (h : 0 < m) : Diffeo TangleSpace TangleSpace :=
  (Units.mk0 m h.ne' • ContinuousLinearEquiv.refl ℝ Projection.Space).toDiffeomorph

lemma magnify_diag (m : ℝ) (h : 0 < m) :
    Diagonal (magnify m h) (m * ·) m :=
  ⟨fun _ _ => rfl, h.ne'⟩

lemma pushFrame_base (B : TangleCategory.Frame BoxInterior) (r : OpenUnit)
    (h : ∀ x ∈ support B, thickness x < r.val) :
    pullFrame BoxInterior (base r) (pushFrame B) = B := by
  funext x
  by_cases hx : x ∈ support B
  · exact (pullFrame_germ _ (base_near (h x hx))).trans (congrFun (pushFrame_eq B) x)
  rw [show B x = 0 from not_not.mp hx]
  by_contra hn
  have m := (localDiffeoAt_diffeo (base r) x).supp_iff.mp hn
  obtain ⟨y, e⟩ := pushFrame_supp _ m
  have hy : y ∈ support B := (pushFrame_same B y).mpr (e.symm ▸ m)
  cases (base r).injective ((base_core (h y hy).le).trans e)
  exact hx hy

def realTime (c t : OpenUnit) : ℝ := c.val * clock t

lemma realTime_mono (c) : StrictMono (realTime c) :=
  fun _ _ k => mul_lt_mul_of_pos_left (clock_mono k) c.prop.1

lemma realTime_onto (c) : Surjective (realTime c) := by
  intro y
  obtain ⟨t, e⟩ : ∃ t, clock t = y / c.val := timeDiffeo.surjective _
  exact ⟨t, by rw [realTime, e, mul_div_cancel₀ _ c.prop.1.ne']⟩

lemma realTime_midpointTime (c) : realTime c timeOrigin = 0 := by
  rw [realTime, clock_origin, mul_zero]

def sliceDiffeo (c t : OpenUnit) : Diffeo TangleSpace TangleSpace :=
  (spreadHome (clock t)).trans (magnify c.val c.prop.1)

lemma floor_diagonal (c t) :
    Diagonal (sliceDiffeo c t)
      (fun x => (c.val * liftSize (clock t)) * stretch (clock t) x)
      (c.val * liftSize (clock t)) := by
  refine ⟨fun x q => ?_, (mul_pos c.prop.1 (liftSize_pos _)).ne'⟩
  change c.val • liftSize (clock t) • (stretch (clock t) x, q) = _
  rw [smul_smul]
  rfl

lemma floor_eq (r c t x) :
    scaledDiffeo r c (x, t) = (realTime c t, sliceDiffeo c t (base r x)) := by
  rw [scaledDiffeo_eq, unscaledCoords_eq]
  rfl

abbrev transportedFrame (r c : OpenUnit) (w : TangleCategory.Frame SmoothCylinder) :
    TangleCategory.Frame MovieSpace :=
  send (scaledDiffeo r c) w

variable {r : OpenUnit} (c : OpenUnit)

lemma to_transportedFrame (p : CylinderPoints) :
    p ∈ support w ↔ scaledDiffeo r c p ∈ support (transportedFrame r c w) :=
  (localDiffeoAt_diffeo (scaledDiffeo r c) p).same (congrFun (return_send (scaledDiffeo r c) w) p)

lemma transportedFrame_slab (h : SupportedInside r w) (t) :
    pullFrame TangleSpace (sliceDiffeo c t) (slab (transportedFrame r c w) (realTime c t)) =
      pushFrame (slice w t) := by
  have g := pushFrame_base (slice w t) r (fun x m => h (x, t)
    (fun z => m (pullFrame_mono (b' := 0) z)))
  funext v
  obtain ⟨x, rfl⟩ : ∃ x, base r x = v := (base r).surjective v
  apply (localDiffeoAt_diffeo _ x).cancel.mp
  rw [g, (localDiffeoAt_diffeo _ x).smoothAt.pullFrame_comp (localDiffeoAt_diffeo _ _).smoothAt]
  have k :=
    back_square (timeEmbedding_smooth t x) (localDiffeoAt_diffeo (scaledDiffeo r c) _).smoothAt
    ((localDiffeoAt_diffeo (sliceDiffeo c t) _).smoothAt.comp (localDiffeoAt_diffeo (base r) x).smoothAt)
    (ins_smooth (realTime c t) _) (.of_eq (funext (floor_eq r c t))) (transportedFrame r c w)
  rw [transportedFrame, return_send] at k
  exact k.symm

lemma SharpSlice.transportedFrame (p : SharpSlice w t) (h : SupportedInside r w) :
    ((wall (transportedFrame r c w)).slice (realTime c t)).generic := by
  have k := transportedFrame_slab c h t
  rw [leaf_eq]
  · exact ((floor_diagonal c t).sharpProjection k).mp p.sharp
  intro v m
  obtain ⟨y, rfl⟩ : ∃ y, sliceDiffeo c t y = v := (sliceDiffeo c t).surjective _
  obtain ⟨x, rfl⟩ : ∃ x, base r x = y := (base r).surjective y
  rw [← floor_eq] at m
  have i := (to_transportedFrame _ _).mpr m
  apply ((localDiffeoAt_diffeo _ _).same (congrFun k _)).mp
  rw [base_core (h _ i).le]
  exact (pushFrame_same _ _).mp (p.hits i)

lemma AllSlicesSharp.transportedFrame (b : AllSlicesSharp w) (h : SupportedInside r w) (s) :
    ((wall (transportedFrame r c w)).slice s).generic := by
  obtain ⟨t, rfl⟩ := realTime_onto c s
  exact (b t).transportedFrame c h

lemma frame_pullback_eq (S : BallEvaluation.FramedSheet) :
    BallEvaluation.coordinateSurface S = wall (pullFrame MovieSpace coordinateDiffeo
        (S.frame : TangleCategory.Frame StateIso.Space.toOpenManifold)) := by
  refine congrArg₂ FramedSurface.mk (Set.ext fun p => ?_) (funext fun p => ?_)
  · exact ((localDiffeoAt_diffeo coordinateDiffeo p).supp_iff.trans S.frame_ne).symm
  · rw [pullFrame_eq, coordinateDiffeo_d]
    rfl

lemma ConicalImage.frame_pullback {K : BallOperations} {s : TangleCategory.Filling K
      (fillingAmbient OrientedCylinder)} (h : ConicalImage u s.w r c)
    {D : BallOperation K (ConeMovie.boundaryLink u)} (e : TangleCategory.Represents D
        ((cylinderToBall r c).pushforwardDrawing s)) :
    BallEvaluation.coordinateSurface D.d.surface = wall (transportedFrame r c s.w) := by
  rw [frame_pullback_eq, h.frame _ _ e]
  unfold transportedFrame
  rw [scaledDiffeo, ← send_step]
  rfl

lemma InitiallyZero.pos (q : InitiallyZero w timeOrigin) {S : BallEvaluation.FramedSheet}
    (e : BallEvaluation.coordinateSurface S = wall (transportedFrame r c w)) :
    ∀ x ∈ S.support, 0 < x 0 := by
  intro x m
  obtain ⟨y, rfl⟩ := euclideanEquiv.surjective x
  obtain ⟨⟨z, t⟩, rfl⟩ : ∃ p, scaledDiffeo r c p = y := (scaledDiffeo r c).surjective y
  change _ ∈ (BallEvaluation.coordinateSurface S).support at m
  rw [e] at m
  have i :=
    (to_transportedFrame c (z, t)).mpr (show scaledDiffeo r c (z, t) ∈
        support (transportedFrame r c w) from m)
  have ht : timeOrigin < t := lt_of_not_ge (fun k => i (q z t k))
  rw [floor_eq]
  exact lt_of_eq_of_lt (realTime_midpointTime c).symm (realTime_mono c ht)

end

end OAI.Geometry.Skein.SignedDisk.StateIso

namespace OAI.Geometry.Skein.SignedDisk.StateIso

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter
open Function hiding support
open scoped _root_.Topology _root_.Manifold
open Skein TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Projection

abbrev emptyBoundary := BoundarySite .nil .nil

abbrev EmptySlot := Placement StateIso.emptyBoundary StateIso.emptyBoundary

abbrev slide (s : EmptySlot) : CylinderPoints → CylinderPoints := Prod.map s.f id

def shiftX (b x : ℝ) := (x+b)/2

def Side (s : EmptySlot) (b : ℝ) :=
  ∀ x : BoxPoints, boxCoords (s.f x) = (shiftX b (boxCoords x).1, (boxCoords x).2)

lemma emptySlot_here (s : EmptySlot) (x) : LocalDiffeoAt BoxInterior BoxInterior s.f x :=
  s.preservesOrientation.regular x

lemma slide_here (s : EmptySlot) (x) : LocalDiffeoAt SmoothCylinder SmoothCylinder (slide s) x :=
  (emptySlot_here _ _).prod (localDiffeoAt_id (A := openUnitInterval))

variable (T : TangleOperations)

abbrev stack :
    BinaryPlacement StateIso.emptyBoundary StateIso.emptyBoundary emptyBoundary := T.stack ..

abbrev stackTangles : ClosedTangle → ClosedTangle → ClosedTangle := (stack T).obj

lemma sideL : Side (stack T).l (-1) := by
  intro x
  rw [show (stack T).l.f = Prod.map id leftHalf from (T.stack_eq ..).1]
  rfl

lemma sideR : Side (stack T).r 1 := by
  intro x
  rw [show (stack T).r.f = Prod.map id rightHalf from (T.stack_eq ..).2.1]
  rfl

lemma stackTangles_emptyTangle :
    stackTangles T StateIso.emptyTangle StateIso.emptyTangle = emptyTangle := by
  apply tangle_ext
  funext ⟨y, x⟩
  rcases lt_trichotomy x.val 0 with h|h|h
  · obtain ⟨z, e⟩ : (y, x) ∈ range (stack T).l.f := by
      rw [show (stack T).l.f = Prod.map id leftHalf from (T.stack_eq ..).1]
      exact ⟨(y, ⟨2*x.val+1, by constructor <;> linarith [x.prop.1]⟩),
        Prod.ext rfl (Subtype.ext (by change (2*x.val+1-1)/2 = x.val; ring))⟩
    rw [← e]
    exact ((emptySlot_here (stack T).l z).cancel (b' := 0)).mp (congrFun ((stack T).innerL ..) z)
  · have cut := ((T.stack_eq ..).2.2 StateIso.emptyTangle StateIso.emptyTangle).2.2 y
    rw [show x = 0 from Subtype.ext h]
    have k : OrderedConfig.nil.config.w = 0 := by
      funext v
      simp [FramedPoints.w, OrderedConfig.nil, emptyConfig, FramedPoints.empty]
    rw [k] at cut
    exact cut
  · obtain ⟨z, e⟩ : (y, x) ∈ range (stack T).r.f := by
      rw [show (stack T).r.f = Prod.map id rightHalf from (T.stack_eq ..).2.1]
      exact ⟨(y, ⟨2*x.val-1, by constructor <;> linarith [x.prop.2]⟩),
        Prod.ext rfl (Subtype.ext (by change (2*x.val-1+1)/2 = x.val; ring))⟩
    rw [← e]
    exact ((emptySlot_here (stack T).r z).cancel (b' := 0)).mp (congrFun ((stack T).innerR ..) z)

structure IsSpatialStack (w w' z : TangleCategory.Frame SmoothCylinder) : Prop where
  left : pullFrame SmoothCylinder (slide (stack T).l) z = w
  right : pullFrame SmoothCylinder (slide (stack T).r) z = w'
  bare : MapsTo Prod.fst (support z) (range (stack T).l.f ∪ range (stack T).r.f)

lemma isSpatialStack {K : BallOperations} {a : ClosedTangle}
    {w w' : TangleCategory.Filling K (fillingAmbient OrientedCylinder)}
    {z : Films K (stackTangles T StateIso.emptyTangle StateIso.emptyTangle) a} {l r}
    (L : RestrictsTo (stack T).l w z.val l)
    (R : RestrictsTo (stack T).r w' z.val r)
    (h : SupportedIn z (range (stack T).l.f ∪ range (stack T).r.f)ᶜ) :
    IsSpatialStack T w.w w'.w z.val.w := by
  refine ⟨L.2, R.2, fun p m => by_contradiction fun i => m ?_⟩
  rw [h i]
  -- Replace lower frame pointwise.
  change product (stackTangles T StateIso.emptyTangle StateIso.emptyTangle) p = _
  rw [stackTangles_emptyTangle]
  rfl

variable {T} {s : EmptySlot} {b : ℝ}

open scoped ContDiff in
def shiftHome (b : ℝ) : Diffeo TangleSpace TangleSpace where
  toFun v := (shiftX b v.1, v.2)
  invFun v := (2*v.1-b, v.2)
  left_inv v := Prod.ext (by dsimp [shiftX]; ring) rfl
  right_inv v := Prod.ext (by dsimp [shiftX]; ring) rfl
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun v : Projection.Space => (shiftX b v.1, v.2)) by
    unfold shiftX; fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun v : Projection.Space => (2*v.1-b, v.2)) by fun_prop).contMDiff

lemma diag_shift (b : ℝ) : Diagonal (shiftHome b) (shiftX b) 1 :=
  ⟨fun _ _ => by rw [one_smul]; rfl, one_ne_zero⟩

lemma Side.diagramGerm (h : Side s b)
    {B C : TangleCategory.Frame BoxInterior} (k : pullFrame BoxInterior s.f C = B) (u : Band) :
    DiagramGerm (shiftHome b) (pushFrame B) (pushFrame C) u.val := by
  refine (show ∀ᶠ x in 𝓝 u.val, x ∈ Band from isOpen_Ioo.mem_nhds u.prop).mono fun x i q => ?_
  by_cases m : (x, q) ∈ range boxCoords
  · obtain ⟨y, e⟩ := m
    rw [← e]
    apply (boxCoords_here y).cancel.mp
    rw [back_square (boxCoords_here y).smoothAt (localDiffeoAt_diffeo (shiftHome b) _).smoothAt
      (emptySlot_here s y).smoothAt (boxCoords_here _).smoothAt (.of_forall (fun z => (h z).symm))]
    rw [pushFrame_eq, pushFrame_eq, k]
  · have n : shiftHome b (x, q) ∉ range boxCoords := by
      rintro ⟨y, e⟩
      have e' := congrArg Prod.snd e
      exact m ⟨(y.1, ⟨x, i⟩), Prod.ext rfl e'⟩
    rw [pushFrame_off _ m]
    exact pullFrame_mono (b' := 0) (pushFrame_off _ n)

lemma Side.sharp (h : Side s b)
    {B C : TangleCategory.Frame BoxInterior} (k : pullFrame BoxInterior s.f C = B)
    (p : SharpProjection (pushFrame B)) (x : BoxPoints) :
    (framedLink (pushFrame C)).GenericAt (boxCoords (s.f x)).1 := by
  rw [h x]
  exact ((h.diagramGerm k x.2).sharp_iff (diag_shift b)).mp (p _)

variable {w w' z : TangleCategory.Frame SmoothCylinder} {t : OpenUnit}

lemma slide_slice (k : pullFrame SmoothCylinder (slide s) z = w) (t) :
    pullFrame BoxInterior s.f (slice z t) = slice w t :=
  slice_square rfl (fun _ => (slide_here s _).smoothAt) (fun _ => (emptySlot_here s _).smoothAt) k

lemma SharpSlice.slideHits (l : SharpSlice w t) (k : pullFrame SmoothCylinder (slide s) z = w)
    {x : BoxPoints} (m : (s.f x, t) ∈ support z) :
    s.f x ∈ support (slice z t) :=
  ((emptySlot_here s x).same (congrFun (slide_slice k t) x)).mp <|
    l.hits (((slide_here s (x, t)).same (congrFun k _)).mpr m)

lemma IsSpatialStack.sharpSlice (h : IsSpatialStack T w w' z) (p : SharpSlice w t)
    (q : SharpSlice w' t) :
    SharpSlice z t := by
  constructor
  · intro x m
    rcases h.bare m with ⟨y,e⟩ | ⟨y,e⟩
    · change _ = x at e
      subst x
      exact p.slideHits h.left m
    · change _ = x at e
      subst x
      exact q.slideHits h.right m
  intro x
  by_cases i : ∃ v, (x, v) ∈ support (pushFrame (slice z t))
  swap
  · exact sharp_off_support (fun _ m => i ⟨_, m⟩)
  obtain ⟨v, m⟩ := i
  obtain ⟨y, e⟩ := pushFrame_supp _ m
  rw [← e] at m
  have n : (y, t) ∈ support z := fun k => (pushFrame_same _ y).mpr m (pullFrame_mono (b' := 0) k)
  rw [← show (boxCoords y).1 = x by rw [e]]
  have i : y ∈ _ := h.bare n
  rcases i with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact (sideL T).sharp (slide_slice h.left t) p.sharp a
  · exact (sideR T).sharp (slide_slice h.right t) q.sharp a

lemma IsSpatialStack.allSlicesSharp (h : IsSpatialStack T w w' z) (p : AllSlicesSharp w)
    (q : AllSlicesSharp w') :
    AllSlicesSharp z :=
  fun t => h.sharpSlice (p t) (q t)

lemma IsSpatialStack.initiallyZero (h : IsSpatialStack T w w' z) (p : InitiallyZero w t)
    (q : InitiallyZero w' t) :
    InitiallyZero z t := by
  intro x d i
  by_contra m
  have j : x ∈ _ := h.bare (show (x, d) ∈ support z from m)
  rcases j with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact ((slide_here _ (a, d)).same (congrFun h.left _)).mpr m (p a d i)
  · exact ((slide_here _ (a, d)).same (congrFun h.right _)).mpr m (q a d i)

end

end OAI.Geometry.Skein.SignedDisk.StateIso

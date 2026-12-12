import OAI.Geometry.ExoticSphere.Annulus.BandDuality
import OAI.Geometry.ExoticSphere.Annulus.DisjointPlacements
import OAI.Geometry.ExoticSphere.Holonomy.Stacking
import OAI.Geometry.Skein.Cylinder.Gluing
import OAI.Geometry.Skein.CylinderReflection
import OAI.Geometry.Skein.PerfectAction

/-!
Stacking bands gives an associative product with a unit. Duality reverses the order of composition.
-/

/-! Associativity, units up to `Isomorphic` on `Skein.TangleOperad` level. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.BandDuality

open Set Function Skein.EnhancedSewing Skein.PhasedTangle Skein.CylinderReparam Skein.Cylinder

variable {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} {F : Skein.TangleOperad}

def stripEmbedding (Y : Manifold.Collars.OrientedManifold 2) (g : Interval) :
    Manifold.Collars.OrientedEmbedding Y.cylinder.inside Y.cylinder.inside :=
  (Rect.mk (.refl Y) g).placement

lemma stripEmbedding_one : stripEmbedding Y 1 = .refl _ :=
  Rect.placement_refl

lemma stripEmbedding_mul (a b : Interval) :
    stripEmbedding Y (a*b) = (stripEmbedding Y b).comp (stripEmbedding Y a) :=
  Rect.placement_seq ⟨.refl Y, b⟩ ⟨.refl Y, a⟩

lemma stripEmbedding_wide {s : Set ℝ} {a : ℝ → Interval}
    (h : HeightFamily Skein.FramedFamily.R s a) :
    PlacementFamily Skein.FramedFamily.R s (fun t => stripEmbedding Y (a t)) :=
  RectFamily.placement (P := Skein.FramedFamily.R) (a := fun t => ⟨.refl Y, a t⟩) ⟨.const _, h⟩

open Manifold.Gluing

lemma stripEmbedding_z (a : Interval) {p} (h : p ∈ range (stripEmbedding Y a).f) :
    a.lo < p.2.val ∧ p.2.val < a.hi := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨a.mono q.2.prop.1, a.mono q.2.prop.2⟩

lemma DisjointPlacements.path_total {I : Type} [Finite I] {M : I → Manifold.Collars.CollaredPiece 2}
    {N : Manifold.Collars.CollaredPiece 2}
    (P : F.OperadLaws) (v : ℝ → BandDuality.DisjointPlacements M N)
    (wide : ∀ i, PlacementFamily Skein.FramedFamily.R unitInterval (fun t => (v t).e i))
    (x : ∀ i, F.nil h (M i)) :
    (F.nil h N).Isomorphic ((v 0).on F h x) ((v 1).on F h x) := by
  refine DisjointPlacements.invariant_of_isotopy P (fun t => v t) ?_ x
  intro r hr i z hz
  apply (wide i z hz).congr
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [show (r w.1).val = w.1 from congrArg Subtype.val (hr ⟨_, hw⟩)]

lemma noop_like (P : F.OperadLaws) (x : F.nil h Y.cylinder) :
    (F.nil h Y.cylinder).Isomorphic ((BandDuality.DisjointPlacements.single (A := Y.cylinder)
          (.refl _)).on F h (fun _ => x)) x :=
  DisjointPlacements.on_unit (M := fun _ => Y.cylinder) P () (BandDuality.DisjointPlacements.single
      (.refl _)) rfl (fun _ => x)

lemma stripEmbedding_like (P : F.OperadLaws) (g : Interval) (x : F.nil h Y.cylinder) :
    (F.nil h Y.cylinder).Isomorphic
      ((BandDuality.DisjointPlacements.single (stripEmbedding Y g)).on F h (fun _ => x)) x := by
  have k :=
    DisjointPlacements.path_total P (fun t => BandDuality.DisjointPlacements.single
        (stripEmbedding Y (g.slide 1 t)))
    (fun _ => stripEmbedding_wide (Interval.slide_high g 1)) (fun _ => x)
  rw [Interval.slide_zero, Interval.slide_one, stripEmbedding_one] at k
  exact k.trans (noop_like P x)

def fork (Y : Manifold.Collars.OrientedManifold 2) (d : OrderedPair) :
    Skein.TangleCategory.SplitPlace Y.cylinder.inside Y.cylinder.inside Y.cylinder.inside where
  l := stripEmbedding Y d.l
  r := stripEmbedding Y d.r
  disjointRanges := disjoint_left.mpr (fun _ m n =>
    ((stripEmbedding_z d.l m).2.trans_le d.le).not_gt (stripEmbedding_z d.r n).1)

def join (Y : Manifold.Collars.OrientedManifold 2) (d : OrderedPair) :
    BandDuality.DisjointPlacements (fun _ : Bool => Y.cylinder) Y.cylinder :=
  DisjointPlacements.binary _ (fork Y d)

abbrev append (F : Skein.TangleOperad) (Y : Manifold.Collars.OrientedManifold 2) (d : OrderedPair)
    (x y : F.nil h Y.cylinder) : F.nil h Y.cylinder :=
  (join Y d).on F h (both x y)

abbrev stack (F : Skein.TangleOperad) (Y : Manifold.Collars.OrientedManifold 2)
    (x y : F.nil h Y.cylinder) :=
  append F Y .half x y

lemma append_change (P : F.OperadLaws) (d e : OrderedPair) (x y : F.nil h Y.cylinder) :
    (F.nil h Y.cylinder).Isomorphic (append F Y d x y) (append F Y e x y) := by
  have k := DisjointPlacements.path_total P (fun t => join Y (d.slide e t))
    (by
      rintro (_|_)
      · exact stripEmbedding_wide (d.slide_family e).l
      · exact stripEmbedding_wide (d.slide_family e).r)
    (both x y)
  rwa [OrderedPair.slide_zero, OrderedPair.slide_one] at k

lemma stack_like (P : F.OperadLaws) {x y x' y' : F.nil h Y.cylinder}
    (a : (F.nil h Y.cylinder).Isomorphic x x') (b : (F.nil h Y.cylinder).Isomorphic y y') :
    (F.nil h Y.cylinder).Isomorphic (stack F Y x y) (stack F Y x' y') :=
  (join Y _).preserves_equivalence P (by rintro (_|_); exact a; exact b)

lemma stack_vacuum_left (P : F.OperadLaws) (x : F.nil h Y.cylinder) :
    (F.nil h Y.cylinder).Isomorphic (stack F Y (F.objectOfBasedTangle emptyTangle) x) x :=
  ((join Y _).on_reindex (fun _ : Unit => true) P
    (fun _ _ _ => rfl) (both (F.objectOfBasedTangle emptyTangle) x) (by
      rintro (_|_) ne
      · exact CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.refl _ _
      exact (ne ⟨(), rfl⟩).elim)).trans (stripEmbedding_like P OrderedPair.half.r x)

lemma stack_vacuum_right (P : F.OperadLaws) (x : F.nil h Y.cylinder) :
    (F.nil h Y.cylinder).Isomorphic (stack F Y x (F.objectOfBasedTangle emptyTangle)) x :=
  ((join Y _).on_reindex (fun _ : Unit => false) P
    (fun _ _ _ => rfl) (both x (F.objectOfBasedTangle emptyTangle)) (by
      rintro (_|_) ne
      · exact (ne ⟨(), rfl⟩).elim
      exact CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.refl _ _)).trans (stripEmbedding_like P OrderedPair.half.l x)

section Triple

private def Left : Bool → Type
| false => Bool
| true => Unit

private def Right : Bool → Type
| false => Unit
| true => Bool

private local instance finite_left (i) : Finite (Left i) := by cases i <;> unfold Left <;> infer_instance
private local instance finite_right (i) : Finite (Right i) := by cases i <;> unfold Right <;> infer_instance

private def leftCode : ∀ i, Left i → Option Bool
| false, false => some false
| false, true => none
| true, _ => some true

private def rightCode : ∀ i, Right i → Option Bool
| false, _ => some false
| true, false => none
| true, true => some true

private lemma leftCode_splits : InputPartition leftCode := by
  constructor
  · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ <;> cases x <;> cases y <;> intro h <;> first | rfl | cases h
  rintro (_|(_|_))
  · exact ⟨⟨false, true⟩, rfl⟩
  · exact ⟨⟨false, false⟩, rfl⟩
  · exact ⟨⟨true, ()⟩, rfl⟩

private lemma rightCode_splits : InputPartition rightCode := by
  constructor
  · rintro ⟨(_|_),x⟩ ⟨(_|_),y⟩ <;> cases x <;> cases y <;> intro h <;> first | rfl | cases h
  rintro (_|(_|_))
  · exact ⟨⟨true, false⟩, rfl⟩
  · exact ⟨⟨false, ()⟩, rfl⟩
  · exact ⟨⟨true, true⟩, rfl⟩

private def leftDisjointPlacements (Y : Manifold.Collars.OrientedManifold 2) :
    ∀ i, BandDuality.DisjointPlacements (fun _ : Left i => Y.cylinder) Y.cylinder
| false => join Y .half
| true => BandDuality.DisjointPlacements.single (.refl _)

private def rightDisjointPlacements (Y : Manifold.Collars.OrientedManifold 2) :
    ∀ i, BandDuality.DisjointPlacements (fun _ : Right i => Y.cylinder) Y.cylinder
| false => BandDuality.DisjointPlacements.single (.refl _)
| true => join Y .half

private def triLeft (Y : Manifold.Collars.OrientedManifold 2) :
    BandDuality.DisjointPlacements (fun _ : Option Bool => Y.cylinder) Y.cylinder :=
  (join Y .late).subst leftCode_splits (leftDisjointPlacements Y)

private def triRight (Y : Manifold.Collars.OrientedManifold 2) :
    BandDuality.DisjointPlacements (fun _ : Option Bool => Y.cylinder) Y.cylinder :=
  (join Y .early).subst rightCode_splits (rightDisjointPlacements Y)

private lemma tri_eq : triLeft Y = triRight Y := by
  apply DisjointPlacements.ext
  suffices ∀ i, (triLeft Y).e i = (triRight Y).e i by intro i; rw [this]
  rintro (_|(_|_))
  · unfold triLeft triRight
    erw [DisjointPlacements.e_subst _ leftCode_splits _ false true,
        DisjointPlacements.e_subst _ rightCode_splits _ true false]
    exact (stripEmbedding_mul OrderedPair.late.l OrderedPair.half.r).symm.trans
      ((congrArg (stripEmbedding Y) OrderedPair.alignM).trans (stripEmbedding_mul ..))
  · unfold triLeft triRight
    erw [DisjointPlacements.e_subst _ leftCode_splits _ false false,
        DisjointPlacements.e_subst _ rightCode_splits _ false ()]
    exact (stripEmbedding_mul OrderedPair.late.l OrderedPair.half.l).symm.trans
      (congrArg (stripEmbedding Y) OrderedPair.alignL)
  · unfold triLeft triRight
    erw [DisjointPlacements.e_subst _ leftCode_splits _ true (),
        DisjointPlacements.e_subst _ rightCode_splits _ true true]
    exact (congrArg (stripEmbedding Y) OrderedPair.alignR).trans (stripEmbedding_mul ..)

private def three {A : Sort*} (x y z : A) : Option Bool → A
| some false => x
| none => y
| some true => z

lemma stack_assoc (P : F.OperadLaws) (x y z : F.nil h Y.cylinder) :
    (F.nil h Y.cylinder).Isomorphic (stack F Y (stack F Y x y) z)
      (stack F Y x (stack F Y y z)) := by
  let w := three x y z
  suffices l : (F.nil h Y.cylinder).Isomorphic ((triLeft Y).on F h w)
      (append F Y .late (stack F Y x y) z) by
    rw [tri_eq] at l

    refine ((append_change P _ .late _ _).trans l.symm).trans ?_
    refine CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.trans ?_
      (append_change P .early .half _ _)
    unfold triRight
    refine (DisjointPlacements.on_subst _ _ _ P w).trans ?_
    apply DisjointPlacements.preserves_equivalence _ P
    rintro (_|_)
    · exact noop_like P x
    · rw [show (fun t => w (rightCode true t)) = both y z from by funext t; cases t <;> rfl]
      exact CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.refl _ _
  unfold triLeft
  refine (DisjointPlacements.on_subst _ _ _ P w).trans ?_
  apply DisjointPlacements.preserves_equivalence _ P
  rintro (_|_)
  · rw [show (fun t => w (leftCode false t)) = both x y from by funext t; cases t <;> rfl]
    exact CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.refl _ _
  · exact noop_like P z

end Triple

open AnnularWords

lemma join_l :
    ((join Y .half).e false).f = Prod.map id Skein.TangleCategory.leftHalf :=
  funext (fun p => Prod.ext rfl (Subtype.ext (OrderedPair.half_l p.2.val)))

lemma join_r :
    ((join Y .half).e true).f = Prod.map id Skein.TangleCategory.rightHalf :=
  funext (fun p => Prod.ext rfl (Subtype.ext (OrderedPair.half_r p.2.val)))

lemma composeLabels_eq (R : PhasedCategories) (b : CylinderOps) (x y : BandLabel h Y) :
    composeLabels b x y = (join Y .half).wire (both x y) := by
  rw [join, DisjointPlacements.wire_binary R.emptyBoundaryOps, composeLabels,
      Holonomy.pair_split R b Y h
    (fork Y .half) join_l join_r]

lemma stack_wire (P : F.OperadLaws) (x y : BandLabel h Y) :
    (F.nil h Y.cylinder).Isomorphic (stack F Y (F.objectOfBasedTangle x) (F.objectOfBasedTangle y))
      (F.objectOfBasedTangle ((join Y .half).wire (both x y))) := by
  have e : (fun i => F.objectOfBasedTangle ((both x y : Bool → BandLabel h Y) i)) =
      (both (F.objectOfBasedTangle x) (F.objectOfBasedTangle y) : Bool → F.nil h Y.cylinder) := by
    funext i; cases i <;> rfl
  unfold stack append
  rw [← e]
  exact (join Y .half).actual P (both x y)

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {G : Skein.TangleOperad.PerfectAction H R}

lemma stack_composeLabels (P : G.action.OperadLaws) (b : CylinderOps) (x y : BandLabel h Y) :
    (G.action.nil h Y.cylinder).Isomorphic (stack G.action Y (G.action.objectOfBasedTangle x)
        (G.action.objectOfBasedTangle y))
      (G.action.objectOfBasedTangle (composeLabels b x y)) := by
  rw [composeLabels_eq R]
  exact stack_wire P x y

lemma reflects_equivalence (G : Skein.TangleOperad.PerfectAction H R) {x y : BandLabel h Y}
    (e : (G.action.nil h Y.cylinder).Isomorphic (G.action.objectOfBasedTangle x)
        (G.action.objectOfBasedTangle y)) :
    (SurfaceCategory R h Y).Isomorphic x y :=
  CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.lift
    (F := (H.hull (R.emptyBoundaryCategory h Y.cylinder)).inclusionFunctor)
    (H.hull _).fullyFaithful e

lemma composeLabels_unit_l (P : G.action.OperadLaws) (b : CylinderOps) (x : BandLabel h Y) :
    (SurfaceCategory R h Y).Isomorphic (composeLabels b emptyTangle x) x :=
  reflects_equivalence G ((stack_composeLabels P b emptyTangle x).symm.trans
      (stack_vacuum_left P _))

lemma composeLabels_unit_r (P : G.action.OperadLaws) (b : CylinderOps) (x : BandLabel h Y) :
    (SurfaceCategory R h Y).Isomorphic (composeLabels b x emptyTangle) x :=
  reflects_equivalence G ((stack_composeLabels P b x emptyTangle).symm.trans
      (stack_vacuum_right P _))

lemma composeLabels_assoc (P : G.action.OperadLaws) (b : CylinderOps) (x y z : BandLabel h Y) :
    (SurfaceCategory R h Y).Isomorphic (composeLabels b (composeLabels b x y) z)
      (composeLabels b x (composeLabels b y z)) := by
  apply reflects_equivalence G
  refine ((stack_composeLabels P b _ z).symm.trans
    (stack_like P (stack_composeLabels P b x y).symm (.refl ..))).trans ?_
  refine (stack_assoc P _ _ _).trans ?_
  exact (stack_like P (.refl ..) (stack_composeLabels P b y z)).trans (stack_composeLabels P b x _)

end Annulus.BandDuality

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.BandDuality
open Set Function Skein.EnhancedSewing Skein.PhasedTangle Skein.Cylinder AnnularWords

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (b : CylinderOps)

open Skein.TangleCategory Manifold.Gluing

abbrev underlyingFrame (x : BandLabel h Y) : Field (cylinder Y) := makeField x.tangle.w x.phase

lemma underlyingFrame_inj : Injective (underlyingFrame (h := h) (Y := Y)) :=
  fun _ _ e => PhasedTangle.ext (congrArg Field.frame e) (congrArg Field.phase e)

lemma straight_void :
    b.straight (0 : SurfacePoints h Y) = (Skein.EnhancedSewing.emptyTangle : BandLabel h Y) := by
  refine PhasedTangle.ext ((b.through (0 : SurfacePoints h Y)).1.trans ?_)
    (b.through (0 : SurfacePoints h Y)).2
  have e : (0 : SurfacePoints h Y).points.w = 0 := by
    funext x; simp [FramedPoints.w, FramedPoints.empty, show (0 : SurfacePoints h Y).points = FramedPoints.empty _ from rfl]
  rw [e]; rfl

lemma look_dualLabel (x : BandLabel h Y) :
    gaugePull (cylinder Y) (flipBand Y) 1 (underlyingFrame (dualLabel b x)) =
      underlyingFrame x := by
  let f := b.backtrack (0 : SurfacePoints h Y) 0
  rw [show flipBand Y = f.embedding.f from (b.bounce_map ..).symm]
  exact Field.ext (f.underlying.inner x.tangle) ((div_one _).trans (f.over x))

lemma dualLabel_dualLabel (x : BandLabel h Y) :
    dualLabel b (dualLabel b x) = x := by
  apply underlyingFrame_inj
  conv_rhs =>
    rw [← look_dualLabel b x, ← look_dualLabel b (dualLabel b x)]
  symm
  funext p
  refine (pullField_comp (flipBand_here p).smoothAt (flipBand_here _).smoothAt _).trans ?_
  rw [flipBand_involutive.comp_self, gaugePull_id]

lemma underlyingFrame_dualLabel (x : BandLabel h Y) :
    underlyingFrame (dualLabel b x) = gaugePull (cylinder Y) (flipBand Y) 1
      (underlyingFrame x) := by
  conv_lhs =>
    rw [← look_dualLabel b (dualLabel b x), dualLabel_dualLabel]

lemma dualLabel_vacuum :
    dualLabel b (Skein.EnhancedSewing.emptyTangle : BandLabel h Y) = Skein.EnhancedSewing.emptyTangle :=
  underlyingFrame_inj ((underlyingFrame_dualLabel b Skein.EnhancedSewing.emptyTangle).trans
      (gaugePull_zero _))

lemma backtrack_split (R : PhasedCategories) :
    b.backtrack (0 : SurfacePoints h Y) 0 =
      R.emptyBoundaryOps.one h Y.cylinder Y.cylinder.neg (unflipPlacement Y) := by
  refine phasedUnary_span ?_ Skein.EnhancedSewing.emptyTangle ?_
  · rw [(R.emptyBoundaryOps.unary_supported ..).1, b.bounce_map]; rfl
  · rw [R.emptyBoundaryOps.unary_empty]
    exact congrArg PhasedTangle.minus (dualLabel_vacuum b)

lemma composeLabels_l (x y : BandLabel h Y) :
    gaugePull (cylinder Y) (stackingOperation b Y h).leftEmbedding.f 1
      (underlyingFrame (composeLabels b x y)) = underlyingFrame x :=
  Field.ext ((stackingOperation b Y h).underlying.innerL _ _) ((div_one _).trans
      ((stackingOperation b Y h).overL x y))

lemma composeLabels_r (x y : BandLabel h Y) :
    gaugePull (cylinder Y) (stackingOperation b Y h).rightEmbedding.f 1
      (underlyingFrame (composeLabels b x y)) = underlyingFrame y :=
  Field.ext ((stackingOperation b Y h).underlying.innerR _ _) ((div_one _).trans
      ((stackingOperation b Y h).overR x y))

lemma composeLabels_out (x y : BandLabel h Y) (p)
    (out : p ∉ range (stackingOperation b Y h).leftEmbedding.f ∪
        range (stackingOperation b Y h).rightEmbedding.f) :
    underlyingFrame (composeLabels b x y) p = 0 := by
  suffices underlyingFrame (composeLabels b x y) p = underlyingFrame
      (composeLabels b (h := h) Skein.EnhancedSewing.emptyTangle
        Skein.EnhancedSewing.emptyTangle) p by
    rw [this, composeLabels, Holonomy.pair_vacuum]
    rfl
  exact Fiber.ext ((stackingOperation b Y _).underlying.outside _ _ _ _ out)
    ((stackingOperation b Y _).out _ _ _ _ out)

private lemma localIso (l : Manifold.Collars.OrientedEmbedding Y.cylinder.inside Y.cylinder.inside)
    (z) :
    Skein.FramedFamily.LocalDiffeoAt (cylinder Y) (cylinder Y) l.f z :=
      l.preservesOrientation.regular z

private lemma square (l r : Manifold.Collars.OrientedEmbedding Y.cylinder.inside Y.cylinder.inside)
    (eq : flipBand Y ∘ l.f = r.f ∘ flipBand Y) (p : Field (cylinder Y)) :
    gaugePull (cylinder Y) l.f 1 (gaugePull (cylinder Y) (flipBand Y) 1 p) =
      gaugePull (cylinder Y) (flipBand Y) 1 (gaugePull (cylinder Y) r.f 1 p) := by
  funext z
  rw [pullField_comp (localIso l z).smoothAt (flipBand_here _).smoothAt,
      pullField_comp (flipBand_here z).smoothAt (localIso r _).smoothAt, eq]

lemma dualLabel_composeLabels (x y : BandLabel h Y) :
    dualLabel b (composeLabels b x y) = composeLabels b (dualLabel b y) (dualLabel b x) := by
  let t := stackingOperation b Y h
  have l : t.leftEmbedding.f = Prod.map id leftHalf := (b.stack_maps ..).1
  have r : t.rightEmbedding.f = Prod.map id rightHalf := (b.stack_maps ..).2
  apply underlyingFrame_inj
  funext p
  by_cases hp : p ∈ range t.leftEmbedding.f ∪ range t.rightEmbedding.f
  · rcases hp with ⟨q,rfl⟩ | ⟨q,rfl⟩
    · apply (gaugePull_cancel (g := 1) (localIso t.leftEmbedding q).bij.2).mp
      have e : flipBand Y ∘ t.leftEmbedding.f = t.rightEmbedding.f ∘ flipBand Y := by
        rw [l, r]
        funext z
        exact Prod.ext rfl (Subtype.ext (by
          change (-((z.2.val-1)/2)) = (-z.2.val+1)/2; ring))
      erw [underlyingFrame_dualLabel, square t.leftEmbedding t.rightEmbedding e, composeLabels_r,
          composeLabels_l, underlyingFrame_dualLabel]
    · apply (gaugePull_cancel (g := 1) (localIso t.rightEmbedding q).bij.2).mp
      have e : flipBand Y ∘ t.rightEmbedding.f = t.leftEmbedding.f ∘ flipBand Y := by
        rw [r, l]
        funext z
        exact Prod.ext rfl (Subtype.ext (by
          change (-((z.2.val+1)/2)) = (-z.2.val-1)/2; ring))
      erw [underlyingFrame_dualLabel, square t.rightEmbedding t.leftEmbedding e, composeLabels_l,
          composeLabels_r, underlyingFrame_dualLabel]
  · have z : p.2 = 0 :=
      not_not.mp fun ne => hp (Holonomy.halves_mem b h p ne)
    have fixed : flipBand Y p = p :=
      Prod.ext rfl (Subtype.ext (by
        change -p.2.val = p.2.val; rw [z]; exact neg_zero))
    rw [underlyingFrame_dualLabel, composeLabels_out b (dualLabel b y) _ p hp]
    refine Eq.trans ?_ (congrFun (gaugePull_zero (B := cylinder Y) (flipBand Y)) p)
    apply gaugePull_mono
    rw [fixed]
    exact composeLabels_out b x y p hp

lemma compress_onto {n} {M N : Manifold.Collars.OrientedManifold n}
    (j : Manifold.Collars.OrientedEmbedding M N) (h : Surjective j.f) :
    j.Compresses :=
  ⟨fun _ => .refl _, rfl, Skein.FramedFamily.SmoothAt.global
      (A := Skein.FramedFamily.R.prod N.toOpenManifold)
    (B := N.toOpenManifold) (fun _ => Skein.FramedFamily.smoothAt_snd), fun _ _ p => p, fun x _ => h x⟩

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

private lemma unrev_full (R : PhasedCategories) (s : PhasedSite h) :
    (R.unrev s).FullyFaithful := by

  let F := fun d =>
    Morita.QuasiFunctor (R.C s.minus) (R.C (s.minus.orient d)).op (PhasedTangle.orient d)
  have H {d d'} (e : d = d') (a : F d) (p : a.FullyFaithful) :
      (Eq.mp (congrArg F e) a : F d').FullyFaithful := by cases e; exact p
  exact H s.piece.cell.orientation.neg_neg (R.rev s.minus) (R.revFF s.minus)

private lemma through_full {I J K : Type} {A : Morita.IndexedCategory I}
    {B : Morita.IndexedCategory J} {C : Morita.IndexedCategory K}
    {f g} {F : Morita.QuasiFunctor A B f} {G : Morita.QuasiFunctor B C g} (p : F.FullyFaithful)
      (q : G.FullyFaithful) :
    (F.compose G).FullyFaithful := by
  intro i j
  rw [funext (F.compose_h G)]
  exact (q _ _).comp (p _ _)

lemma mirror_full {P : TangleCategories} (L : PhaseLift P) :
    (b.mirror L.phased (0 : SurfacePoints h Y) 0).FullyFaithful := by
  have h : (L.phased.one (b.backtrack (0 : SurfacePoints h Y) 0)).FullyFaithful := by
    rw [backtrack_split b L.phased]
    exact L.compress _ _ _ _ (compress_onto _ flipBand_involutive.surjective)
  exact through_full h (unrev_full L.phased _)

end Annulus.BandDuality

end

end OAI.Geometry.ExoticSphere

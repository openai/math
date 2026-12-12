import OAI.Geometry.Skein.SignedDisk.TangleCategory.Coherence
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Connectors
import OAI.Geometry.Skein.SignedDisk.TangleCategory.FixedEnds

/-!
Inserting connectors at moving ends gives commutative transport squares for both tangle projections.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

namespace Motion

variable {h : EnhancedSewing.PhaseMode} (A : CylinderAlgebra h)
variable {M N : Manifold.Collars.CollaredPiece 2} {b : PathTime → Background h M}
  {c : PathTime → Background h N}

abbrev isOpFamily (F : ∀ t, Unary (b t) (c t)) :=
  InsertionFamilyOn R unitIntervalSet (fun t => F (timeAt t))

abbrev feeds (F : ∀ t, Unary (b t) (c t)) (x : ∀ t, DecoratedTangle (b t)) (t) :=
  applyUnary (F t) (x t)

lemma map_family (F : ∀ t, Unary (b t) (c t)) (hF : isOpFamily F) (x : ∀ t, DecoratedTangle (b t))
    (hx : wide x) : wide (feeds F x) :=
  haveI : T2Space R.X := inferInstanceAs (T2Space ℝ)
  hF.insert_familyOn .refl (show IsCompact (unitIntervalSet : Set ℝ) from isCompact_Icc)
    (fun t _ => x (timeAt t)) (fun _ => hx)

def TransportSquare (x y : ∀ t, DecoratedTangle (b t)) (a : A.Hom (x .lo) (y .lo))
    (f : A.Hom (x .hi) (y .hi)) : Prop :=
  ∀ (hx : wide x) (hy : wide y) {N : Manifold.Collars.CollaredPiece 2} {d : Background h N}
    (F : ∀ t, Unary (b t) d) (hF : isOpFamily F),
    A.trace (pathOfFamily _ (map_family F hF y hy)) ⋄ A.send (F .lo) a =
      A.send (F .hi) f ⋄ A.trace (pathOfFamily _ (map_family F hF x hx))

namespace TransportSquare

lemma one (x : ∀ t, DecoratedTangle (b t)) : TransportSquare A x x (A.one _) (A.one _) := by
  intro _ _ N d F hF
  rw [A.send_one, A.send_one, CategoryTheory.BigradedDG.Morita.cohomComp_id,
      CategoryTheory.BigradedDG.Morita.id_cohomComp]

lemma const {d : Background h M} {x y : DecoratedTangle d} (a : A.Hom x y) :
    TransportSquare A (fun _ => x) (fun _ => y) a a := by
  intro _ _ N d F hF
  exact A.natural
    ⟨_, congrArg F timeAt_zero, congrArg F timeAt_one, hF⟩ a

variable {A}
variable {x y z : ∀ t, DecoratedTangle (b t)}
variable {a : A.Hom (x .lo) (y .lo)} {f : A.Hom (x .hi) (y .hi)}

lemma mul {e : A.Hom (y .lo) (z .lo)} {g : A.Hom (y .hi) (z .hi)}
    (v : TransportSquare A y z e g) (u : TransportSquare A x y a f) (hy : wide y) :
    TransportSquare A x z (e ⋄ a) (g ⋄ f) := by
  intro hx hz N d F hF
  rw [A.mul, A.mul]
  exact CylinderAlgebra.paste_across (u hx hy F hF) (v hy hz F hF)

lemma send (u : TransportSquare A x y a f) (F : ∀ t, Unary (b t) (c t))
    (hF : isOpFamily F) (hx : wide x) (hy : wide y) :
    TransportSquare A (feeds F x) (feeds F y)
      (A.send (F .lo) a) (A.send (F .hi) f) := by
  intro _ _ _ _ G hG
  rw [← A.nested, ← A.nested]
  exact u hx hy (fun t => nest (G t) (F t)) (nest_wide hG hF)

lemma pull {d : Background h M} {x y : PathTime → DecoratedTangle d}
    {a : A.Hom (x .lo) (y .lo)} {f : A.Hom (x .hi) (y .hi)}
    (u : TransportSquare A x y a f) (hx : wide x) (hy : wide y) :
    A.trace (pathOfFamily y hy) ⋄ a = f ⋄ A.trace (pathOfFamily x hx) := by
  have k := u hx hy (fun _ => selfOp d) (.const _)
  simp only [A.self] at k
  exact k

end TransportSquare
end Motion

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

namespace Motion

open ResolutionCube
open Lee.Diagram (OrientedBoundary)
variable {A B : OrientedBoundary}

private lemma realizesTransportChangeAux {x : ℝ → MovieMap.Tangle A B} (h : Tangle.IsFamily x)
    {g : ℝ → ℝ} (d : ContDiff ℝ ∞ g)
    {τ : WebSector.Base} (l : g (-1) = -1) (r : g 1 = 1) :
    RealizesTransport x ((h.comp d).familyTransport τ (-1) 1) := by
  rw [h.familyTransport_comp τ d]
  rw [l, r]
  exact .familyTransport _

private lemma realizesTransportChange {x : ℝ → MovieMap.Tangle A B} (h : Tangle.IsFamily x)
    {g : ℝ → ℝ} (d : ContDiff ℝ ∞ g)
    (l : g (-1) = -1) (r : g 1 = 1)
    {a b : MovieMap.Tangle A B} {f : TransportIso .special a b}
    (t : RealizesTransport (x ∘ g) f) : RealizesTransport x f := by
  cases t; exact realizesTransportChangeAux h d l r

lemma tanglePath_realizesTransport {p q : OrderedConfig} (x : PathTime → TanglePresentation p q)
    (h : IsSmoothFamily x) :
    RealizesTransport (fun t => (x (parametrize t)).basedTangle.toTangle)
      (transport (x .lo) (x .hi) (tanglePath x h)) := by
  apply realizesTransportChange h (smoothParam_smooth.comp smoothTime_smooth)
    (by rw [Function.comp_apply, smoothTime_start, smoothParam_zero])
    (by rw [Function.comp_apply, smoothTime_finish, smoothParam_one])
  let w := walk _ _ (tanglePath x h)
  have e :
      (fun t => (x (parametrize t)).basedTangle.toTangle) ∘ (smoothParam ∘ smoothTime) =
        w.isotopy.step := by
    funext t
    change _ = (w.step t).toTangle
    rw [walk_step]
    exact congrArg BasedTangle.toTangle (x (timeAt (smoothTime t))).tangleRepresentative_eq.symm
  rw [e]
  exact RealizesTransport.of_transportAtBase _ _

variable {p q : PathTime → OrderedConfig}

abbrev HasConstantBoundary (p : PathTime → OrderedConfig) (A : OrientedBoundary) :=
  ∀ t, (p t).orderedDiagram.boundary = A

def withFixedEnds (l : HasConstantBoundary p A) (r : HasConstantBoundary q B)
    (x : Motion.TangleFamily p q) (t : PathTime) :=
  fixEnds (x t).basedTangle.toTangle (l t) (r t)

lemma IsSmoothFamily.isTangleFamily {x : Motion.TangleFamily p q} (h : IsSmoothFamily x)
    (l : HasConstantBoundary p A) (r : HasConstantBoundary q B) :
    IsTangleFamily (withFixedEnds l r x) := h

variable [HasMovieOperations] (E : DiskModel)

structure TransportAlong (x y : Motion.TangleFamily p q)
    (a : E.Hom (x .lo) (y .lo)) (b : E.Hom (x .hi) (y .hi)) : Prop where
  rings : TransportSquare E.ordinary (fun t => (x t).unframed) (fun t => (y t).unframed)
    (E.ordinaryMap a) (E.ordinaryMap b)
  natural_withFixedEnds {A B : OrientedBoundary} (l : HasConstantBoundary p A) (r : HasConstantBoundary q B) :
    NaturalAlong (withFixedEnds l r x) (withFixedEnds l r y)
      (recode (E.reducedMap a) (l _) (r _)) (recode (E.reducedMap b) (l _) (r _))

namespace TransportAlong

lemma one (x : Motion.TangleFamily p q) : TransportAlong E x x (E.one _) (E.one _) where
  rings := by rw [E.C_one,E.C_one]; exact .one _ _
  natural_withFixedEnds {A B} l r := by
    rw [E.P_one, E.P_one]
    erw [identityMap_recode (x .lo).basedTangle.toTangle, identityMap_recode
        (x .hi).basedTangle.toTangle]
    exact NaturalAlong.one (withFixedEnds l r x)

variable {E}

lemma commutes [E.HasTraces] {p q : OrderedConfig} {x y : PathTime → TanglePresentation p q}
    {a : E.Hom (x .lo) (y .lo)} {b : E.Hom (x .hi) (y .hi)}
    (f : TransportAlong E x y a b) (hx : IsSmoothFamily x) (hy : IsSmoothFamily y) :
    E.Commutes (E.pathIso _ _ (tanglePath x hx)) (E.pathIso _ _ (tanglePath y hy)) a b := by
  apply E.commutes
  · rw [E.forward_pathIso, E.forward_pathIso, E.c_pathMap, E.c_pathMap]
    exact f.rings.pull hx.wide hy.wide
  · rw [E.p_forward_pathIso, E.p_forward_pathIso]
    exact f.natural_withFixedEnds (fun _ => rfl) (fun _ => rfl)
      (tanglePath_realizesTransport x hx) (tanglePath_realizesTransport y hy)

end TransportAlong
end Motion

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

namespace Motion

namespace TransportSquare

variable {h : EnhancedSewing.PhaseMode} {A : CylinderAlgebra h}
  {M N : Manifold.Collars.CollaredPiece 2}
  {B : Bool → Manifold.Collars.CollaredPiece 2} {e : PathTime → ∀ i, Background h (B i)}
  {c : PathTime → Background h N}

lemma pair (F : ∀ t, Insertion (e t) (c t)) (hF : InsertionFamilyOn R unitIntervalSet
      (fun t => F (timeAt t)))
    {x y : ∀ t, DecoratedTangle (e t false)} {u v : ∀ t, DecoratedTangle (e t true)}
    (hx : wide x) (hy : wide y) (hu : wide u) (hv : wide v)
    {a a' b b'} (f : TransportSquare A x y a a') (g : TransportSquare A u v b b') :
    TransportSquare A
      (fun t => applyBinary (F t) (x t) (u t))
      (fun t => applyBinary (F t) (y t) (v t))
      (A.send₂ (F .lo) a b) (A.send₂ (F .hi) a' b') :=
  (f.send (fun t => slotL (F t) (v t)) (slotL_wide hF hv) hx hy).mul
    (g.send (fun t => slotR (F t) (x t)) (slotR_wide hF hx) hu hv)
    (map_family _ (slotL_wide hF hv) x hx)

end TransportSquare

open Lee.Diagram (OrientedBoundary)
variable [HasMovieOperations] [IntervalOperations] {E : DiskModel}
  {p q r : PathTime → OrderedConfig}
  {x y : Motion.TangleFamily p q} {u v : Motion.TangleFamily q r}

lemma IsSmoothFamily.stack (hx : IsSmoothFamily x) (hu : IsSmoothFamily u) :
    IsSmoothFamily (fun t => E.stack (x t) (u t)) :=
  BasedTangle.curve.stack hx hu (AdjacentIntervals.plot_const .mid)

lemma TransportAlong.stack [E.RespectsLayouts]
    (hx : IsSmoothFamily x) (hy : IsSmoothFamily y) (hu : IsSmoothFamily u) (hv : IsSmoothFamily v)
    {B : OrientedBoundary} (m : HasConstantBoundary q B)
    {a b c d} (f : TransportAlong E x y a b) (g : TransportAlong E u v c d) :
    TransportAlong E
      (fun t => E.stack (x t) (u t))
      (fun t => E.stack (y t) (v t))
      (E.stackMaps a c) (E.stackMaps b d) where
  rings := by
    rw [E.c_stackMaps, E.c_stackMaps]
    refine TransportSquare.pair (fun t => TangleCategory.vertical (p t) (q t) (r t) .half) ?_
      hx.wide hy.wide hu.wide hv.wide f.rings g.rings
    have : T2Space R.X := inferInstanceAs (T2Space ℝ)
    exact joinFamily _ (show IsCompact (unitIntervalSet : Set ℝ) from isCompact_Icc)
      (.of_signature hx.wide.background) (.of_signature hu.wide.background) (.const _)
  natural_withFixedEnds {A C} l r :=
    NaturalAlong.stack (hx.isTangleFamily l m) (hy.isTangleFamily l m) (hu.isTangleFamily m r) (hv.isTangleFamily m r)
      (fun t => (x t).basedTangle.meets (u t).basedTangle)
      (fun t => (y t).basedTangle.meets (v t).basedTangle)
      (f.natural_withFixedEnds l m) (g.natural_withFixedEnds m r)
      (stk_recode (DiskModel.RespectsLayouts.x_square a c) _ _ _)
      (stk_recode (DiskModel.RespectsLayouts.x_square b d) _ _ _)

end Motion

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

namespace Motion

variable {I : Type}

def FixedRow (p : PathTime → OrderedConfig) : Prop :=
  ∀ t, PairedCategories.row (p t) = PairedCategories.row (p .lo)

lemma hasConstantBoundary {p : PathTime → OrderedConfig} (h : FixedRow p) :
    HasConstantBoundary p (p .lo).orderedDiagram.boundary :=
  fun t => Boundary.row_eq.mp (h t)

variable [HasMovieOperations] (E : DiskModel)

abbrev morphismFamily {p q : OrderedConfig} (x y : TanglePresentation p q) (a : I → E.Hom x y) :
    E.categories.MorphismFamily I p q :=
  ⟨x.way, y.way, a⟩

variable [E.HasTraces]

lemma match_of {p q : OrderedConfig} {x y : PathTime → TanglePresentation p q}
    (hx : IsSmoothFamily x) (hy : IsSmoothFamily y)
    (a : I → E.Hom (x .lo) (y .lo))
    (b : I → E.Hom (x .hi) (y .hi))
    (h : ∀ i, TransportAlong E x y (a i) (b i)) :
    E.categories.EquivalentFamilies (morphismFamily E _ _ a) (morphismFamily E _ _ b) :=
  ⟨_, _, fun i => (h i).commutes hx hy⟩

variable [IntervalOperations] [E.RespectsLayouts]

lemma compare {p q : PathTime → OrderedConfig} (hp : FixedRow p) (hq : FixedRow q)
    {x y : Motion.TangleFamily p q} (hx : IsSmoothFamily x) (hy : IsSmoothFamily y)
    (a : I → E.Hom (x .lo) (y .lo))
    (b : I → E.Hom (x .hi) (y .hi))
    (h : ∀ i, TransportAlong E x y (a i) (b i)) :
    E.connectors.Compare (morphismFamily E _ _ a) (morphismFamily E _ _ b) := by
  let l := fun t => TangleCategory.connector (hp t).symm
  let r := fun t => TangleCategory.connector (hq t)
  have gl : IsSmoothFamily l :=
    curve_connector (p := fun _ => (p .lo).orderedDiagram)
      (p .lo).orderedDiagram.ends.plot_const (BasedTangle.curve.lhs hx)
      (fun _ => (hp _).symm) (fun _ => rfl)
  have gr : IsSmoothFamily r :=
    curve_connector (q := fun _ => (q .lo).orderedDiagram)
      (BasedTangle.curve.rhs hx) (q .lo).orderedDiagram.ends.plot_const
      (fun _ => hq _) (fun _ => hasConstantBoundary hq _)
  exact ⟨_, _, hp .lo, hq .lo, hp .hi, hq .hi,
    match_of E (gl.stack (hx.stack gr)) (gl.stack (hy.stack gr))
      (fun i => E.stackMaps (E.one _) (E.stackMaps (a i) (E.one _)))
      (fun i => E.stackMaps (E.one _) (E.stackMaps (b i) (E.one _)))
      (fun i => TransportAlong.stack gl gl (hx.stack gr) (hy.stack gr) (hasConstantBoundary hp) (.one ..)
        (TransportAlong.stack hx hy gr gr (hasConstantBoundary hq) (h i) (.one ..)))⟩

end Motion

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

/-! Smooth moving lens slots. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

namespace Motion

lemma smooth_rescale {a : ℝ → DiskPlacement} (h : DiskPlacement.plot a) (z) :
    SmoothAt (R.prod Manifold.Collars.planeDisk.toOpenManifold)
      Manifold.Collars.planeDisk.toOpenManifold
      (fun y => (PlaneEquiv.place (a y.1)).f y.2) z := by
  let F : (R.prod Manifold.Collars.planeDisk.toOpenManifold).X → _ :=
    fun y => (PlaneEquiv.place (a y.1)).f y.2
  let r := diskChart.here (F z)
  have d :
      SmoothAt (R.prod Manifold.Collars.planeDisk.toOpenManifold) (vec TransversePlane)
        (diskChart.map ∘ F) z := by
    let g : ℝ × TransversePlane → TransversePlane := fun y => (a y.1).atQ y.2
    have w (p) : SmoothAt (vec (ℝ × TransversePlane)) (vec TransversePlane) g p :=
      (smoothAt_self_iff _ _ _ _).mpr (Eventually.of_forall fun _ =>
        (((h.y.comp contDiff_fst).atX contDiff_snd.fst).prodMk
          ((h.z.comp contDiff_fst).atX contDiff_snd.snd)).contDiffAt)
    rw [show diskChart.map ∘ F = g ∘ (fun y => (y.1, diskChart.map y.2)) from
      funext fun y => PlaneEquiv.plateCoords_place ..]
    exact (w _).comp (smooth_vecPair.mpr (smoothAt_fst.pair
          ((diskChart.smooth _).comp smoothAt_snd)))
  have k :
      SmoothAt (vec TransversePlane) Manifold.Collars.planeDisk.toOpenManifold r.inv
        ((diskChart.map ∘ F) z) :=
    r.localDiffeoAt_inv.smoothAt
  apply (k.comp d).congr
  filter_upwards [d.continuous.eventually r.right] with y hy
  exact diskChart.inj hy

abbrev IsDiskFamily (a : PathTime → DiskPlacement) := DiskPlacement.plot (a ∘ parametrize)

abbrev SmoothOnBox (f : PathTime → boxInterior.X → boxInterior.X) :=
  ∀ z, SmoothAt (R.prod boxInterior) boxInterior (fun y => f (timeAt y.1) y.2) z

lemma planeEquiv_smooth {a : PathTime → DiskPlacement} (h : IsDiskFamily a) :
    SmoothOnBox (PlaneEquiv.slot ∘ a) := by
  intro z
  have p : DiskPlacement.plot (a ∘ timeAt) := h.comp smoothParam_smooth
  exact ((smooth_rescale p _).comp (smoothAt_fst.pair (smoothAt_fst.comp smoothAt_snd))).pair
    (smoothAt_snd.comp smoothAt_snd)

lemma of_planeEquiv {a : PathTime → DiskPlacement} (h : IsDiskFamily a)
    {f : PathTime → boxInterior.X → boxInterior.X}
    (e : ∀ t, f t = PlaneEquiv.slot (a t)) :
    SmoothOnBox f :=
  (show f = PlaneEquiv.slot ∘ a from funext e) ▸ Motion.planeEquiv_smooth h

lemma sideOp_wide {p q r s i j : PathTime → OrderedConfig}
    (F : ∀ t, LineOp (p t) (q t) (r t) (s t) (i t) (j t))
    (L : SmoothOnBox (fun t => ((F t).placements false).f))
    (H : SmoothOnBox (fun t => ((F t).placements true).f))
    {x : ∀ t, boundaryTangles (p t) (q t)}
    {y : ∀ t, boundaryTangles (r t) (s t)}
    (hx : wide x) (hy : wide y)
    (hz : wide (fun t => applyBinary (F t) (x t) (y t))) :
    InsertionFamilyOn R unitIntervalSet (fun t => F (timeAt t)) := by
  refine InsertionSmooth.familyOn ?_ (fun t => PhasedTangle.both (x (timeAt t)) (y (timeAt t))) ?_
    hz
  · rintro (_|_) z _
    · exact (L z).smoothGermWithin
    · exact (H z).smoothGermWithin
  · rintro (_|_)
    · exact hx
    · exact hy

lemma isOpFamily_unary_of_wide {p q r s : PathTime → OrderedConfig}
    (F : ∀ t, Unary (unframedBoundary (p t) (q t)).signature (unframedBoundary (r t)
          (s t)).signature)
    (L : SmoothOnBox (fun t => ((F t).placements ()).f))
    {x : ∀ t, boundaryTangles (p t) (q t)}
    (hx : wide x)
    (hz : wide (feeds F x)) :
    isOpFamily F :=
  InsertionSmooth.familyOn (fun _ z _ => (L z).smoothGermWithin)
    (fun t _ => x (timeAt t)) (fun _ => hx) hz

end Motion

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

/-! Changing axis on a placed pair. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

namespace Motion

variable {p q r s : OrderedConfig} {i j : PathTime → OrderedConfig}

section
variable {T : TangleCategory.TangleOperations} {J : Juxtaposition T} (w : ∀ t, SidePlacement J p q r s (i t) (j t))

abbrev IsPlacementFamily :=
  OrderedPlacements.plot (fun t => (w (parametrize t)).bin)

lemma isSmoothFamily_pair (hw : IsPlacementFamily w) (x : TanglePresentation p q)
    (y : TanglePresentation r s) :
    IsSmoothFamily (fun t => (w t).join x y) := by
  unfold IsSmoothFamily BasedTangle.curve
  simp only [SidePlacement.based_join]
  exact x.basedTangle.curve_const.join y.basedTangle.curve_const hw

lemma pair_wide (hw : IsPlacementFamily w) (x : TanglePresentation p q)
    (y : TanglePresentation r s) :
    InsertionFamilyOn R unitIntervalSet (fun t => (w (timeAt t)).op) :=
  sideOp_wide (fun t => (w t).op)
    (of_planeEquiv (a := fun t => (w t).bin.low) hw.low (fun t => (w t).slots.1))
    (of_planeEquiv (a := fun t => (w t).bin.high) hw.high (fun t => (w t).slots.2))
    (x := fun _ => x.unframed) (y := fun _ => y.unframed)
    (.const x.unframed) (.const y.unframed)
    (isSmoothFamily_pair w hw x y).wide

end

variable [HasMovieOperations] (E : DiskModel) [E.RespectsLayouts]

lemma pair_transportAlong
    (w : ∀ t, SidePlacement E.cubes.juxtaposition p q r s (i t) (j t))
    (hw : IsPlacementFamily w)
    {x x' : TanglePresentation p q} {y y' : TanglePresentation r s} (a : E.Hom x x')
      (b : E.Hom y y') :
    TransportAlong E (fun t => (w t).join x y) (fun t => (w t).join x' y')
      (E.sideMaps (w .lo) a b) (E.sideMaps (w .hi) a b) where
  rings := by
    rw [E.c_sideMaps, E.c_sideMaps]
    exact TransportSquare.pair (fun t => (w t).op) (pair_wide w hw x y)
      (x := fun _ => x.unframed) (y := fun _ => x'.unframed)
      (u := fun _ => y.unframed) (v := fun _ => y'.unframed)
      (.const _) (.const _) (.const _) (.const _)
      (.const E.ordinary (E.ordinaryMap a)) (.const E.ordinary (E.ordinaryMap b))
  natural_withFixedEnds {A B} l r :=
    NaturalAlong.join (u := fun t => (w t).bin.low.toPlanarRescaling)
      (v := fun t => (w t).bin.high.toPlanarRescaling)
      hw.low hw.high
      (fun t => split_fixEnds ((w t).split x y) (l _) (r _))
      (fun t => split_fixEnds ((w t).split x' y') (l _) (r _))
      (E.reducedMap a) (E.reducedMap b)
      (join_recode (DiskModel.RespectsLayouts.y_square (w .lo) a b) _ _)
      (join_recode (DiskModel.RespectsLayouts.y_square (w .hi) a b) _ _)

end Motion

namespace DiskModel
open Motion
variable [HasMovieOperations] (E : DiskModel) [E.RespectsLayouts] [E.HasTraces] [IntervalOperations]
  {I : Type} {p q r s : OrderedConfig}

lemma y_movieEquiv (e f : SignedDisk.OrderedPair) (a : E.categories.MorphismFamily I p q)
    (b : E.categories.MorphismFamily I r s) :
    E.connectors.Compare (E.categories.sideFamily e a b) (E.categories.sideFamily f a b) := by
  obtain ⟨u, rfl⟩ := axisEquiv.surjective e
  obtain ⟨v, rfl⟩ := axisEquiv.surjective f
  let g (t : PathTime) := axisEquiv (u.blend v t.pos)
  rw [← show g .lo = axisEquiv u from congrArg axisEquiv (u.blend_left v),
    ← show g .hi = axisEquiv v from congrArg axisEquiv (u.blend_right v)]
  let w t := SidePlacement.usual E.cubes.juxtaposition (g t) p q r s
  have hw : IsPlacementFamily w := by
    unfold IsPlacementFamily
    dsimp only [w, SidePlacement.usual, g]
    simp only [parametrize_pos, axisEquiv.symm_apply_apply]
    exact u.blend_plot v
  have m (p q : OrderedConfig) : FixedRow (fun t => E.categories.cat (g t) p q) := by
    intro t
    rw [PairedCategories.row_cat, PairedCategories.row_cat]
  exact Motion.compare E (m p r) (m q s)
    (isSmoothFamily_pair w hw a.sourceModel b.sourceModel) (isSmoothFamily_pair w hw a.targetModel b.targetModel)
    (fun i => E.sideMaps (w .lo) (a.arrow i) (b.arrow i))
    (fun i => E.sideMaps (w .hi) (a.arrow i) (b.arrow i))
    (fun i => pair_transportAlong E w hw (a.arrow i) (b.arrow i))

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

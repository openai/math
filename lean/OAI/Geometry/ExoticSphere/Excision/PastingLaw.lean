import OAI.Geometry.ExoticSphere.Excision.EvaluationRelations
import OAI.Geometry.ExoticSphere.Excision.RadialSmoothing
import OAI.Geometry.Skein.BoundaryAction.Isotopy
import OAI.Geometry.Skein.BoundaryAction.Seam
import OAI.Geometry.Skein.PrismEvaluation.LocalReplacement
import OAI.Geometry.Skein.SeamNormalization.BandReplacement

/-!
Isotopy invariance extends evaluation from straight tangles to the seam and proves the pasting law.
-/

/-! Post-motion from travel with varying seam wire. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

variable [HasMovieOperations] {r : PhasedCategories} {R : FilmEvaluation K r}
variable {P : GradedEvaluation R} {B : GluingAdjoints r}
variable {HL : Morita.LeftModule (r.C (boundarySite h s.L))}
  {HR : Morita.LeftModule (r.C (boundarySite h s.R))}
variable {J : SewnModule B (round s).toCutTriple HL HR}

open Skein.BoundaryAction.MovieComposition

theorem PieceEvaluations.straightIsotopyInvariant [IsotopyAndCompression]
    (C : PieceEvaluations P J) :
    C.StraightIsotopyInvariant := by
  intro p l n w m u
  let e := B.gluing.pair (SeamIsotopy.west s) p
  let f := B.gluing.pair (SeamIsotopy.east s) p
  let a (t : ℝ) : Sheet K (leftPieceWire B.gluing l (m t)) :=
    (u.straight t).left C.rigid
  let b (t : ℝ) : Sheet K (rightPieceWire B.gluing (m t) n) :=
    (u.straight t).right C.rigid
  have hc : IsPreconnected unitIntervalSet := isPreconnected_Icc
  have ha : SheetFamily FramedFamily.R unitIntervalSet a :=
    u.half C.rigid hc false (pair_wide e (x := fun _ => l) (.const _) u.isFamily)
  have hb : SheetFamily FramedFamily.R unitIntervalSet b :=
    u.half C.rigid hc true (pair_wide f (x := fun t => (m t).minus)
      (y := fun _ => n) u.isFamily.opposite (.const _))
  have coin := C.balance (wireMovieOfFamily u.isFamily K) (a 0) (b 1) (a 1) (b 0)
    (arrives C.left e l ha u.isFamily)
    (departs (A := endAt s.seam.toCollaredPiece.cell p) (x := m) C.right f n hb u.isFamily)
  rw [wireMovieOfFamily, degree_trace, zero_koszulSign, one_smul] at coin
  rw [PieceEvaluations.evaluateStraight, PieceEvaluations.evaluateStraight,
      u.permutationSign_const hc zero01 one01]
  exact congrArg _ coin.symm

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

open Radial Skein.PrismEvaluation
open Skein.CupCap hiding field

namespace CornerRounding

variable (t : SmoothCutoff) (d : SeamNormalization.Depth)

def width (d : SeamNormalization.Depth) : OpenUnit := ⟨d.val, d.pos, d.lt_one⟩

lemma high (d : SeamNormalization.Depth) : d.east.hi < d.val := by rw [d.east_hi]; linarith [d.pos]

def profile : Radial.Profile where
  transition := t
  width := d.east
  pos := by rw [d.east_lo]; positivity [d.pos]
  small := (high d).trans d.lt_one

variable (soft : Bool)

def route := (profile t d).cup soft d.val

lemma lift : SeamNormalization.SweepLift t d (route t d soft) where
  flow := (profile t d).cup_flow soft (high d)
  low := (profile t d).cup_initial soft (high d).le
  high := (profile t d).cup_final soft _ rfl rfl

def roundedHeight := (profile t d).roundedHeight soft

lemma rescaleTime_route :
    rescaleTime d.val (route t d soft) = roundedHeight t d soft :=
  funext fun z => (profile t d).cup_back soft _ d.pos.ne' z.1 z.2

end CornerRounding
open CornerRounding

variable {Y : Manifold.Collars.OrientedManifold 2} {p q : SurfacePoints h Y}
variable {σ : Seam (boundarySite h W) Y}
variable {r : OpenUnit} {a : SeamNormalization.CylinderTangle p q} {t : SmoothCutoff}
  {d : SeamNormalization.Depth} {soft : Bool}
variable {u v : GermDiagram K (Interior W)}

structure CompatibleProfileReplacement (σ : Seam (boundarySite h W) Y) (r : OpenUnit)
    (a : SeamNormalization.CylinderTangle p q)
    (t : SmoothCutoff) (d : SeamNormalization.Depth) (soft : Bool)
      (u v : GermDiagram K (Interior W)) : Prop where
  near : ReplaceProfile d.val (seamChart σ) a (roundedHeight t d soft) u v
  far : ReplaceProfile r.val (seamChart σ) a (roundedHeight t d soft) u v

section Insert

variable {x y : EnhancedSewing.PhasedTangle (boundarySite h W)}
variable {w : Sheet K x} {w' : Sheet K y}

def CollaredAt (σ : Seam (boundarySite h W) Y) (r : OpenUnit) (p : SurfacePoints h Y)
    (w : Sheet K x) :=
  CollaredThrough w r ∧ SeamNormalization.ProductNearSeam σ p r.val (decoratedTangle x)

lemma CollaredAt.mono (h : CollaredAt σ r p w) {k : OpenUnit} (le : k ≤ r) :
    CollaredAt σ k p w :=
  ⟨h.1.mono le, h.2.mono le⟩

lemma CollaredAt.compatibleProfileReplacement (h : CollaredAt σ r p w) (le : d.val ≤ r.val)
    {F : Movie K (decoratedTangle x) (decoratedTangle y)}
    (hF : SeamNormalization.SeamMovie σ a d (route t d soft) F)
    (i : Inserted (width d) F w w') :
    CompatibleProfileReplacement σ r a t d soft w.val w'.val where
  near := by
    rw [← rescaleTime_route]
    exact wall_replaceProfile (k := width d) (h.mono (k := width d) le).1
      (h.mono (k := width d) le).2 (CornerRounding.lift t d soft) le_rfl hF le_rfl i
  far := by
    rw [← rescaleTime_route]
    exact wall_replaceProfile (k := width d) h.1 h.2 (CornerRounding.lift t d soft) le hF le i

end Insert

namespace CornerRounding

abbrev cornerPlane := Manifold.Gluing.openBand.prod openUnitInterval

abbrev cornerProduct (Y : Manifold.Collars.OrientedManifold 2) := Y.toOpenManifold.prod cornerPlane

def xy (p : Rounding.OpenRect) : XY := (p.1.val, p.2.val)

def toAmbient (z : (cornerProduct Y).X) : (extendedDomain Y).X := (z.1, xy z.2)

lemma xy_localDiffeo (p : Rounding.OpenRect) : LocalDiffeoAt cornerPlane Flat xy p := by
  have h : LocalDiffeoAt (R.prod R) Flat id (xy p) :=
    (localDiffeoAt_flat_prod (xy p)).of_left (g := id) (.refl ..)
  have h1 : LocalDiffeoAt Manifold.Gluing.openBand R Subtype.val p.1 :=
    Manifold.Orientation.positive_band_val.regular _
  have h2 : LocalDiffeoAt openUnitInterval R Subtype.val p.2 :=
    Manifold.Orientation.positive_pos_val.regular _
  exact h.comp (h1.prod h2)

lemma toAmbient_localDiffeo (z : (cornerProduct Y).X) :
    LocalDiffeoAt (cornerProduct Y) (extendedDomain Y) toAmbient z :=
  localDiffeoAt_id.prod (xy_localDiffeo z.2)

def collarChart (σ : Seam (boundarySite h W) Y) (z : (cornerProduct Y).X) :=
  W.toCollaredPiece.body.innerCollar (σ.band.f (z.1, z.2.1), z.2.2)

lemma collarChart_eq (σ : Seam (boundarySite h W) Y) :
    collarChart σ = seamChart σ ∘ toAmbient := by
  funext z
  dsimp only [comp_apply, collarChart, seamChart, toAmbient, xy]
  rw [show toBand _ = z.2.1 from Subtype.ext (band_val z.2.1.2),
      show toOpenTime _ = z.2.2 from Subtype.ext (pos_val z.2.2.2)]

lemma collarChart_localDiffeo (σ : Seam (boundarySite h W) Y) (z : (cornerProduct Y).X) :
    LocalDiffeoAt (cornerProduct Y) (Inner W.toCollaredPiece) (collarChart σ) z := by
  rw [collarChart_eq]
  exact ((chart_seamChart σ le_rfl).localDiffeoAt _ ⟨z.2.1.2, z.2.2.2⟩).comp
    (toAmbient_localDiffeo z)

abbrev cornerNeighborhood (r : OpenUnit) : Set Manifold.Gluing.Rounding.OpenRect := {p | |p.1.val| < r.val ∧ p.2 < r}

lemma cornerNeighborhood_iff (r : OpenUnit) (p : Rounding.OpenRect) :
    xy p ∈ PrismEvaluation.square r.val ↔ p ∈ cornerNeighborhood r :=
  ⟨fun h => ⟨abs_lt.mpr h.1, h.2.2⟩,
   fun h => ⟨abs_lt.mp h.1, p.2.2.1, h.2⟩⟩

variable {e : PointedManifold}

abbrev seamPlot (σ : Seam (boundarySite h W) Y) (z : SmoothProbe e (cornerProduct Y)) :=
  z.via (collarChart_localDiffeo σ z.imagePoint).smoothAt

lemma isLocalDiffeo_seamPlot (σ : Seam (boundarySite h W) Y) (z : SmoothProbe e (cornerProduct Y))
    (hz : isLocalDiffeo z) :
    isLocalDiffeo (seamPlot σ z) :=
  (collarChart_localDiffeo ..).comp hz

abbrev roundedCollarPlot (t : SmoothCutoff) (d : SeamNormalization.Depth) (soft : Bool)
    (z : SmoothProbe e (cornerProduct Y)) :=
  (z.via (toAmbient_localDiffeo z.imagePoint).smoothAt).via
    (smoothAt_prodMap_id (smooth_pair ((profile t d).roundedHeight_smooth soft)))

end CornerRounding

namespace CompatibleProfileReplacement

variable (st : CompatibleProfileReplacement σ r a t d soft u v)
include st

include a

lemma pins : v.labeledGerms = u.labeledGerms := st.near.marks

lemma exists_collarCoords {x} (ne : v.field x ≠ u.field x) :
    ∃ y z, z ∈ cornerNeighborhood (width d) ∧ x = collarChart σ (y, z) := by
  obtain ⟨⟨y, z⟩, hz, rfl⟩ : x ∈ seamChart σ '' rectangle Y d.val :=
    not_not.mp fun hx => ne (st.near.eq_off_image hx)
  have hz' := square_mono d.lt_one.le hz
  refine ⟨y, (⟨z.1, hz'.1⟩, ⟨z.2, hz'.2⟩), (cornerNeighborhood_iff ..).mp hz, ?_⟩
  rw [collarChart_eq]
  rfl

lemma support (y : Y.X) {p} (hp : p ∈ cornerNeighborhood r) :
    collarChart σ (y, p) ∈ TangleCategory.support v.w ↔
      (y, roundedHeight t d soft (xy p)) ∈ TangleCategory.support a.flat.field.frame := by
  rw [collarChart_eq, comp_apply]
  have hz : toAmbient (Y := Y) (y, p) ∈ rectangle Y r.val := (cornerNeighborhood_iff ..).mpr hp
  refine (((chart_seamChart σ r.2.2.le).localDiffeoAt _ hz).same
      (a := (pullFlow a.flat (roundedHeight t d soft)).frame) (b := v.w)
      (congrArg Fiber.frame (st.far.reads hz))).symm.trans
    (pullFlow_supp a.flat ((profile t d).roundedHeight_smooth soft)
      (fun _ => (profile t d).roundedHeight_sub soft) y (xy p))

lemma pullback {e : PointedManifold} (z : SmoothProbe e (cornerProduct Y))
    (hp : z.imagePoint.2 ∈ cornerNeighborhood r) :
    (seamPlot σ z).pullbackAt v.field =
      (roundedCollarPlot t d soft z).pullbackAt a.flat.field := by
  let w := z.via (toAmbient_localDiffeo z.imagePoint).smoothAt
  have hw : w.imagePoint ∈ rectangle Y r.val := (cornerNeighborhood_iff ..).mpr hp
  have g := ((chart_seamChart σ r.2.2.le).localDiffeoAt _ hw).smoothAt
  have k : (seamPlot σ z).f = (w.via g).f :=
    funext fun _ => congrFun (collarChart_eq σ) _
  exact (SmoothProbe.germ _ _ (EventuallyEq.of_eq k) _).trans
    ((w.read_eq g (st.far.reads hw)).trans
      (SmoothProbe.draw_framePhase a w ((profile t d).roundedHeight_smooth soft)))

end CompatibleProfileReplacement
end Excision.SeamIsotopy

/-!
## Arch matching

Slots (outer and inner) read in native smooth bands and wall panels.
-/

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

open Radial CornerRounding
open Skein.CupCap hiding field

abbrev SeamBoundary (s : Manifold.Collars.CornerCut W) := (seamPiece s).frame

abbrev boundarySeam (s : Manifold.Collars.CornerCut W) (h : PhaseMode) :
    Seam (boundarySite h W) (SeamBoundary s) :=
  (round s).toCutTriple.pair.seam h

def pieceBoundarySeam (s : Manifold.Collars.CornerCut W) (h : PhaseMode) :
    (i : Bool) → Seam (boundarySite h (piece s i)) (SeamBoundary s)
  | false => (round s).toCutTriple.pairL.seam h
  | true => (round s).toCutTriple.pairR.seam h

lemma pieceBoundarySeam_band (i : Bool) :
    (pieceBoundarySeam s h i).band.f = SeamIsotopy.through s i := by cases i <;> rfl

namespace CornerRounding

variable {r : OpenUnit}

lemma eventually_abs_lt (r : OpenUnit) : ∀ᶠ p : Band in 𝓝 0, |p.val| < r.val := by
  have z : |(0:Band).val| < r.val := by
    rw [show (0 : Band).val = 0 from rfl, abs_zero]
    exact r.2.1
  exact continuous_subtype_val.abs.continuousAt.eventually (eventually_lt_nhds z)

lemma rect_mem (r : OpenUnit) :
    ∀ᶠ p in halfStripFilter, p ∈ cornerNeighborhood r :=
  (tendsto_fst.eventually (eventually_abs_lt r)).and (tendsto_snd.eventually
      (eventually_lt_atBot r))

lemma rect_shorter {P : Rounding.OpenRect → Prop} (h : ∀ᶠ p in halfStripFilter, P p) :
    ∀ᶠ d in SeamNormalization.nearZero, ∀ p ∈ cornerNeighborhood (width d), P p := by
  obtain ⟨u, hu, v, hv, h⟩ := mem_prod_iff.mp h
  obtain ⟨x, hx, hxu⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨y, hy⟩ := inwardGerm_iff.mp hv
  filter_upwards [SeamNormalization.nearZero_lt hx, SeamNormalization.nearZero_lt y.2.1] with d h1
    h2 p hp
  exact h ⟨hxu (show dist p.1.val 0 < x from by simpa using hp.1.trans h1),
    hy _ (hp.2.trans h2)⟩

lemma quad_shorter {P : Rounding.OpenSquare → Prop} (h : ∀ᶠ p in quadrantFilter, P p) :
    ∀ᶠ d in SeamNormalization.nearZero, ∀ p : Rounding.OpenSquare, p.1 < width d → p.2 < width d →
      P p := by
  obtain ⟨u, hu, v, hv, h⟩ := mem_prod_iff.mp h
  obtain ⟨x, hx⟩ := inwardGerm_iff.mp hu
  obtain ⟨y, hy⟩ := inwardGerm_iff.mp hv
  filter_upwards [SeamNormalization.nearZero_lt x.2.1, SeamNormalization.nearZero_lt y.2.1] with d
    h1 h2 p hx' hy'
  exact h ⟨hx _ (hx'.trans h1), hy _ (hy'.trans h2)⟩

variable (i : Bool)

def flip (p : Rounding.OpenRect) : Manifold.Gluing.Rounding.OpenRect := (orientBand i p.1, p.2)

lemma flip_flip (p : Rounding.OpenRect) : flip i (flip i p) = p :=
  Prod.ext (sign_comp i p.1) rfl

lemma flip_tends : Tendsto (flip i) halfStripFilter halfStripFilter :=
  ((tends_sign i).comp tendsto_fst).prodMk tendsto_snd

lemma flip_localDiffeo (p : Rounding.OpenRect) : LocalDiffeoAt cornerPlane cornerPlane (flip i) p :=
  (show LocalDiffeoAt Manifold.Gluing.openBand Manifold.Gluing.openBand
      (orientBand i) p.1 from sign_local i p.1).prod localDiffeoAt_id

def roundCorner (p : Rounding.OpenRect) : Manifold.Gluing.Rounding.OpenRect :=
  (depth i (unround p).2, (unround p).1)

lemma into_tends : Tendsto (CornerRounding.roundCorner i) halfStripFilter halfStripFilter :=
  ((tends_depth i).comp unround_filter.snd).prodMk unround_filter.fst

lemma into_smoothAt (p : Rounding.OpenRect) :
    SmoothAt cornerPlane cornerPlane (CornerRounding.roundCorner i) p :=
  let g : LocalDiffeoAt cornerPlane (openUnitInterval.prod openUnitInterval) unround p :=
    Rounding.standard.inner.symm.isLocalDiffeomorph p
  (((depth_localDiffeo ..).smoothAt.comp smoothAt_snd).pair smoothAt_fst).comp g.smoothAt

lemma roundedHeight_into (t : SmoothCutoff) (d : SeamNormalization.Depth) (p : Rounding.OpenRect) :
    roundedHeight t d false (xy (flip i p)) = roundedHeight t d true
      (xy (CornerRounding.roundCorner i p)) := by
  let f := profile t d
  have e : f.roundedHeight false (p.1.val, p.2.val) =
      f.roundedHeight true ((unround p).2.val, (unround p).1.val) :=
    f.roundedHeight_pattern (v := toHalf p.2) (m := toHalf (unround p).1) (l := toHalf (unround p).2) (by
      rw [show (p.1, toHalf p.2) = Rounding.includeRect p from rfl,
        ← Rounding.standard.map.apply_symm_apply (Rounding.includeRect p),
        ← Rounding.standard.map_inner_symm p]
      rfl)
  cases i
  · exact (f.roundedHeight_neg false ..).trans (e.trans (f.roundedHeight_neg true ..).symm)
  · exact e

variable (s) (h : PhaseMode)

structure CompatibleAt (r : OpenUnit) (p : Rounding.OpenRect) : Prop where
  reflected_mem : flip i p ∈ cornerNeighborhood r
  rounded_mem : CornerRounding.roundCorner i p ∈ cornerNeighborhood r
  square : ∀ᶠ q in 𝓝 p, ∀ y,
    (pieceInclusion s i).f (collarChart (pieceBoundarySeam s h i) (y, flip i q)) =
      collarChart (boundarySeam s h) (y, CornerRounding.roundCorner i q)

lemma eventually_compatible (r : OpenUnit) :
    ∀ᶠ p in halfStripFilter, CornerRounding.CompatibleAt s i h r p := by
  have C : OpenBasis halfStripFilter := (openBasis_nhds _).prod openBasis_inwardGerm
  filter_upwards [flip_tends i |>.eventually (rect_mem r),
    into_tends i |>.eventually (rect_mem r),
    C (joint_square s i)] with p h1 h2 h3
  refine ⟨h1, h2, h3.mono fun q e y => ?_⟩
  rw [collarChart, pieceBoundarySeam_band]
  exact e y

def CollarSquare (r : OpenUnit) :=
  ∀ (y : (SeamBoundary s).X) (w : OpenUnit), w < r → ∀ z,
    SeamIsotopy.collar s (s.seam.body.innerCollar (y, w), z) = collarChart (boundarySeam s h)
      (y, z, w)

lemma square : ∀ᶠ r in inwardGerm, CollarSquare s h r :=
  (inwardGerm_down (outer_square s)).mono fun _ hs y w hw z => hs w hw.le y z

structure CompatibleWidth (r : OpenUnit) (d : SeamNormalization.Depth) : Prop where
  square : CollarSquare s h r
  le : width d ≤ r
  round : ∀ i, ∀ p ∈ cornerNeighborhood (width d), CornerRounding.CompatibleAt s i h r (flip i p)
  quad : ∀ i, ∀ p : Rounding.OpenSquare, p.1 < width d → p.2 < width d → CornerRounding.CompatibleAt s i h r (SeamIsotopy.roundCorner p)

lemma small (hs : CollarSquare s h r) :
    ∀ᶠ d in SeamNormalization.nearZero, CompatibleWidth s h r d := by
  have wp (i) := rect_shorter ((flip_tends i).eventually (eventually_compatible s i h r))
  have wu (i) := quad_shorter (form_filter.eventually (eventually_compatible s i h r))
  filter_upwards [SeamNormalization.nearZero_lt r.2.1, eventually_all.mpr wp, eventually_all.mpr wu]
    with d hd' hp hu
  exact ⟨hs, hd'.le, hp, hu⟩

end CornerRounding

variable {i : Bool} {r : OpenUnit} {d : SeamNormalization.Depth}

lemma CornerRounding.CompatibleWidth.in_pieceInclusion (hs : CornerRounding.CompatibleWidth s h r d)
    (x : (piece s i).toCollaredPiece.inside.X)
    (y : (SeamBoundary s).X) {p : Rounding.OpenRect} (hp : p ∈ cornerNeighborhood (width d))
    (e : (pieceInclusion s i).f x = collarChart (boundarySeam s h) (y, p)) :
    ∃ q, CornerRounding.CompatibleAt s i h r q ∧ x = collarChart (pieceBoundarySeam s h i)
      (y, flip i q) := by
  obtain ⟨u, hu⟩ := (collar_pieceInclusion_iff s (s.seam.body.innerCollar (y, p.2)) p.1 i).mp
    ⟨x, e.trans (hs.square y _ (hp.2.trans_le hs.le) p.1).symm⟩
  have huz : u < width d := calc
    u.val = |(depth i u).val| := (depth_abs ..).symm
    _ < _ := by rw [← hu]; exact hp.1
  let q := SeamIsotopy.roundCorner (p.2, u)
  have hi : CornerRounding.roundCorner i q = p := by
    rw [CornerRounding.roundCorner, show unround q =
        (p.2, u) from Rounding.standard.inner.symm_apply_apply _]
    exact Prod.ext hu.symm rfl
  have ht := hs.quad i (p.2, u) hp.2 huz
  exact ⟨q, ht, (pieceInclusion s i).inj (by rw [e, ht.square.self_of_nhds, hi])⟩

variable {p q : SurfacePoints h (SeamBoundary s)} {a : SeamNormalization.CylinderTangle p q}
  {t : SmoothCutoff}
variable {u v : UnrestrictedSheet K W}

namespace CompatibleProfileReplacement

variable {u' v' : UnrestrictedSheet K (piece s i)}
variable (hw : CompatibleProfileReplacement (boundarySeam s h) r a t d true u v)
variable (hi : CompatibleProfileReplacement (pieceBoundarySeam s h i) r a t d false u' v')
include hw hi

lemma match_hit (y : (SeamBoundary s).X) {p : Rounding.OpenRect}
    (hp : CornerRounding.CompatibleAt s i h r p) :
    halfField s i v.field (collarChart (pieceBoundarySeam s h i) (y, flip i p)) =
      v'.field (collarChart (pieceBoundarySeam s h i) (y, flip i p)) := by
  let z := SmoothProbe.self (cornerProduct (SeamBoundary s)) (y, p)
  let j := z.fst.pair (z.snd.via (flip_localDiffeo i _).smoothAt)
  let k := z.fst.pair (z.snd.via (into_smoothAt i _))
  let J := seamPlot (pieceBoundarySeam s h i) j
  have hj : isLocalDiffeo j := localDiffeoAt_id.prod (flip_localDiffeo i p)
  apply J.recover (isLocalDiffeo_seamPlot _ _ hj)
  calc
    _ = (piecePlot s i J).pullbackAt v.field := half_pullback ..
    _ = (seamPlot (boundarySeam s h) k).pullbackAt v.field :=
      SmoothProbe.germ _ _ ((z.snd.tendsto_base.eventually hp.square).mono fun _ e => e _) _
    _ = _ := ((hw.pullback k hp.rounded_mem).trans
      (SmoothProbe.germ (roundedCollarPlot t d true k) (roundedCollarPlot t d false j) (.of_forall fun x =>
        congrArg (fun b => (x.1, b)) (roundedHeight_into i t d x.2).symm) _)).trans
        (hi.pullback j hp.reflected_mem).symm

lemma match_half (hs : CornerRounding.CompatibleWidth s h r d)
    (eq : halfField s i u.field = u'.field) :
    halfField s i v.field = v'.field := by
  funext x
  by_cases e : v'.field x = u'.field x
  · by_cases f : v.field ((pieceInclusion s i).f x) = u.field ((pieceInclusion s i).f x)
    · exact Eq.trans (gaugePull_mono f) ((congrFun eq x).trans e.symm)
    obtain ⟨y, p, hp, he⟩ := hw.exists_collarCoords f
    obtain ⟨q, hq, rfl⟩ := hs.in_pieceInclusion x y hp he
    exact hw.match_hit hi y hq
  obtain ⟨y, p, hp, rfl⟩ := hi.exists_collarCoords e
  exact flip_flip i p ▸ hw.match_hit hi y (hs.round i p hp)

end CompatibleProfileReplacement

lemma approachesSeam_segment {u : UnrestrictedSheet K W}
    (hs : ∀ x, centralSlice s x ∈ TangleCategory.support u.w →
      ∀ᶠ t in 𝓝 0, SeamIsotopy.collar s (x, t) ∈ TangleCategory.support u.w) :
    ApproachesSeam s u := by
  intro x hx
  have h := tendsto_const_nhds (x := x) |>.prodMk_nhds (tends_depth true)
  apply ((collar_localDiffeo s (x, 0)).continuous.tendsto.comp h).frequently
  exact ((tends_depth true).eventually (hs x hx)).mono (fun z hz =>
    ⟨hz, mt (collar_centralSlice s x _).mp (depth_ne true z)⟩) |>.frequently

lemma Straight.segment {m : SeamTangle s p} (hu : SeamIsotopy.Straight m u)
    (x : s.seam.toCollaredPiece.inside.X) :
    ∀ᶠ t in 𝓝 0, SeamIsotopy.collar s (x, t) ∈ TangleCategory.support u.w ↔ x ∈
      TangleCategory.support (decoratedTangle m).field.frame :=
  hu.center.mono fun t e =>
    ((collar_localDiffeo s (x, t)).same (a := (seamField m).frame)
      (congrArg Fiber.frame (e x))).symm.trans (supp_seamTangle ..)

lemma same_supp (u v : UnrestrictedSheet K W) {x} (e : u.field x = v.field x) :
    x ∈ TangleCategory.support u.w ↔ x ∈ TangleCategory.support v.w :=
  not_congr (by
    change (u.field x).frame = _ ↔ (v.field x).frame = _
    rw [e])

namespace CompatibleProfileReplacement

variable (hw : CompatibleProfileReplacement (boundarySeam s h) r a t d true u v)
variable (hs : CornerRounding.CompatibleWidth s h r d)
include hw hs

lemma segment_near (y : (SeamBoundary s).X) {w : OpenUnit} (hw' : w < r) :
    ∀ᶠ z in 𝓝 0,
      SeamIsotopy.collar s (s.seam.body.innerCollar (y, w), z) ∈ TangleCategory.support v.w ↔
        (y, roundedHeight t d true (0, w.val)) ∈ TangleCategory.support a.flat.field.frame := by
  filter_upwards [eventually_abs_lt r, continuous_subtype_val.continuousAt
    (x := (0 : Band)) |>.eventually (profile t d).roundedHeight_center_collar] with z hz e
  rw [hs.square y _ hw', hw.support y ⟨hz, hw'⟩,
    show roundedHeight t d true (xy (z, w)) = roundedHeight t d true (0, w.val) from e _]

lemma approachesSeam {m : SeamTangle s p} (hu : SeamIsotopy.Straight m u) :
    ApproachesSeam s v := by
  apply approachesSeam_segment
  intro x hx
  by_cases h : ∀ z, v.field (SeamIsotopy.collar s (x, z)) = u.field (SeamIsotopy.collar s (x, z))
  · have hg := (hu.segment x).self_of_nhds.mp ((same_supp _ _ (h 0)).mp hx)
    exact (hu.segment x).mono fun z e => (same_supp _ _ (h z)).mpr (e.mpr hg)
  obtain ⟨_, ne⟩ := not_forall.mp h
  obtain ⟨y, p, hp, e⟩ := hw.exists_collarCoords ne
  have hpr := hp.2.trans_le hs.le
  obtain rfl := (Prod.mk.inj (collar_inj s (e.trans (hs.square y _ hpr p.1).symm))).1
  have f := hw.segment_near hs y hpr
  exact f.mono fun z he => he.mpr (f.self_of_nhds.mp hx)

end CompatibleProfileReplacement
end Excision.SeamIsotopy

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

open Radial CornerRounding
open Skein.CupCap hiding field

variable {c : Gluing}

lemma collaredAt_split {Y : Manifold.Collars.OrientedManifold 2} {L M : SeamAction.BoundaryPiece Y}
    (hc : c.PreservesSeam) (p : SurfacePoints h Y)
    (s : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L.neg M.cell)
      (l : EnhancedSewing.PhasedTangle (endAt L.neg p))
    (m : EnhancedSewing.PhasedTangle (endAt M.cell p))
    (w : Sheet K (W := W) (c.join s p l m)) :
    let pair : SeamAction.Cutting L M := ⟨_, s⟩
    ∀ᶠ r in inwardGerm, CollaredAt (pair.seam h) r p w := by
  intro pair
  obtain ⟨b, hb⟩ := hc.collar s p l m
  filter_upwards [eventually_le_atBot b, nearBoundary_eq ▸ collaredThrough w] with r hr hw
  exact ⟨hw, fun z hz => hb z.1 z.2 (hz.trans_le hr)⟩

variable {p q : SurfacePoints h (SeamBoundary s)}
variable {a : SeamNormalization.CylinderTangle p q} {t : SmoothCutoff}
variable {l : LeftTangle s p} {n : RightTangle s p} {m : SeamTangle s p}
variable {l' : LeftTangle s q} {n' : RightTangle s q} {m' : SeamTangle s q}
variable {d : SeamNormalization.Depth} {r₀ : OpenUnit}

lemma collaredAt_boundarySeam (hc : c.PreservesSeam) (w : Sheet K (whole c l n)) :
    ∀ᶠ r in inwardGerm, CollaredAt (boundarySeam s h) r p w :=
  collaredAt_split (L := leftBoundary s) (M := rightBoundary s) hc p (outer s) l n w

lemma collaredAt_left (hc : c.PreservesSeam) (x : Sheet K (leftPieceWire c l m)) :
    ∀ᶠ r in inwardGerm, CollaredAt (pieceBoundarySeam s h false) r p x :=
  collaredAt_split (L := leftBoundary s) (M := (seamPiece s).side) hc p (SeamIsotopy.west s) l m x

lemma collaredAt_right (hc : c.PreservesSeam) (y : Sheet K (rightPieceWire c m n)) :
    ∀ᶠ r in inwardGerm, CollaredAt (pieceBoundarySeam s h true) r p y :=
  collaredAt_split (L := (seamPiece s).side) (M := rightBoundary s) hc p
    (SeamIsotopy.east s) m.minus n y

lemma GluedStraight.compatibleProfileReplacement (hc : c.PreservesSeam)
    {w : Sheet K (whole c l n)} {x : Sheet K (leftPieceWire c l m)}
      {y : Sheet K (rightPieceWire c m n)}
    (hw : GluedStraight w x y)
    {v : Sheet K (whole c l' n')} {x' : Sheet K (leftPieceWire c l' m')}
      {y' : Sheet K (rightPieceWire c m' n')}
    (hs : CornerRounding.CompatibleWidth s h r₀ d)
    (sw : CompatibleProfileReplacement (boundarySeam s h) r₀ a t d true w.val v.val)
    (sx : CompatibleProfileReplacement (pieceBoundarySeam s h false) r₀ a t d false x.val x'.val)
    (sy : CompatibleProfileReplacement (pieceBoundarySeam s h true) r₀ a t d false y.val y'.val) :
    GluedStraight v x' y' := by
  have hx := sw.match_half sx hs hw.2.left
  have hy := sw.match_half sy hs hw.2.right
  have h : GluesPieces s x'.val y'.val v.val := by
    refine ⟨hx, hy, ?_⟩
    unfold placedLabels
    rw [sw.pins, sx.pins, sy.pins]
    exact hw.2.pins
  exact ⟨straight_of_halves (a := x') (b := y') hc hx hy h.avoidsLabels (sw.approachesSeam hs hw.1),
      h⟩

variable [HasMovieOperations] {r : PhasedCategories} {R : FilmEvaluation K r}
variable {P : GradedEvaluation R} {B : GluingAdjoints r}
variable {HL : Morita.LeftModule (r.C (boundarySite h s.L))}
  {HR : Morita.LeftModule (r.C (boundarySite h s.R))}
variable {J : SewnModule B (round s).toCutTriple HL HR}

section ProfileEvaluation
variable {Y : Manifold.Collars.OrientedManifold 2} {σ : Seam (boundarySite h W) Y}
  {p q : SurfacePoints h Y} {a : SeamNormalization.CylinderTangle p q} {b b' : Skein.PrismEvaluation.XY → ℝ}
  {x y : EnhancedSewing.PhasedTangle (boundarySite h W)} {F : WireMovie K x y}

lemma evaluation_eq_of_profile (P : GradedEvaluation R) (hb : SeamNormalization.SweepLift t d b)
    (hb' : SeamNormalization.SweepLift t d b')
    (hF : SeamNormalization.SeamMovie σ a d b F) {G : WireMovie K x y}
      (hG : SeamNormalization.SeamMovie σ a d b' G) :
    P.evaluate F = P.evaluate G := by
  rw [← P.linear_classOf F, hF.eval_eq hb hG hb', P.linear_classOf G]

lemma exists_equivalentProfile (P : GradedEvaluation R) (soft : Bool)
    (hb : SeamNormalization.SweepLift t d b)
    (hF : SeamNormalization.SeamMovie σ a d b F) :
    ∃ G : WireMovie K x y, SeamNormalization.SeamMovie σ a d (route t d soft) G ∧ P.evaluate G =
      P.evaluate F :=
  let ⟨_, hG⟩ := hF.exists_seamMovie_of_sweepLift hb (CornerRounding.lift t d soft)
  ⟨_, hG, evaluation_eq_of_profile P (CornerRounding.lift t d soft) hb hG hF⟩

end ProfileEvaluation

lemma split_roundedMovie (hJ : RespectsSeam P J) (ht : Covers t a.flat)
    (l : LeftTangle s p) (m : SeamTangle s p) (n : RightTangle s p) :
    ∀ᶠ d in SeamNormalization.nearZero,
    ∀ (l' : LeftTangle s q) (n' : RightTangle s q)
      (F : WireMovie K (whole B.gluing l n) (whole B.gluing l' n')),
      SeamNormalization.SeamMovie (boundarySeam s h) a d (route t d true) F →
      ∃ (m' : SeamTangle s q)
        (G : WireMovie K (leftPieceWire B.gluing l m) (leftPieceWire B.gluing l' m'))
        (H : WireMovie K (rightPieceWire B.gluing m n) (rightPieceWire B.gluing m' n')),
        SeamNormalization.SeamMovie (pieceBoundarySeam s h false) a d (route t d false) G ∧
        SeamNormalization.SeamMovie (pieceBoundarySeam s h true) a d (route t d false) H ∧
        ∀ x y, P.evaluate F ▷ J.pairing l n m x y =
          J.pairing l' n' m' (P.evaluate G ▷ x) (P.evaluate H ▷ y) := by
  filter_upwards [hJ p q a t ht l m n] with d hJ l' n' F hF
  obtain ⟨j, m', k, F', G', H', ⟨_, bf, pf⟩, ⟨_, bg, pg⟩, ⟨_, bh, ph⟩, β⟩ := hJ
  have b := CornerRounding.lift t d true
  have e : whole B.gluing l' n' = whole B.gluing j k :=
    (basedTangleEquiv _).injective (hF.finish_unique b pf bf)
  obtain ⟨rfl, rfl⟩ := B.gluing.join_inj (outer s) q e
  obtain ⟨G, hG, eG⟩ := exists_equivalentProfile (W := s.L) P false bg pg
  obtain ⟨H, hH, eH⟩ := exists_equivalentProfile (W := s.R) P false bh ph
  refine ⟨_, G, H, hG, hH, fun x y => ?_⟩
  rw [evaluation_eq_of_profile P b bf hF pf, eG, eH]
  exact β x y

namespace AgreesOnStraight

variable {C : PieceEvaluations P J} {D : SeamEvaluation (K := K) J}
variable (I : ∀ V, MovieAction K h V)
include I

lemma accepts_seamSlide (hl : AgreesOnStraight C D) (hJ : RespectsSeam P J)
    (ht : Covers t a.flat)
    {w : Sheet K (whole B.gluing l n)} {x : Sheet K (leftPieceWire B.gluing l m)}
      {y : Sheet K (rightPieceWire B.gluing m n)}
    (hw : GluedStraight w x y) :
    ∀ᶠ d in SeamNormalization.nearZero,
    ∀ (l' : LeftTangle s q) (n' : RightTangle s q)
      (F : WireMovie K (whole B.gluing l n) (whole B.gluing l' n')),
      SeamNormalization.SeamMovie (boundarySeam s h) a d (route t d true) F →
      SheetEvaluation.PreservesInsertion P (D p l n) (D q l' n') F w := by
  have hc : B.gluing.PreservesSeam := C.rigid
  obtain ⟨r₀, sq, cw, cx, cy⟩ := ((CornerRounding.square s h).and
    ((collaredAt_boundarySeam hc w).and ((collaredAt_left hc x).and (collaredAt_right hc y)))).exists
  filter_upwards [small s h sq, split_roundedMovie hJ ht l m n] with d hs β l' n' F hF
  obtain ⟨m', G, H, hG, hH, b⟩ := β l' n' F hF
  refine ⟨width d, (cw.mono hs.le).1, fun v iv => ?_⟩
  obtain ⟨x', ix⟩ := (I s.L).fill G x (width d) (cx.mono hs.le).1
  obtain ⟨y', iy⟩ := (I s.R).fill H y (width d) (cy.mono hs.le).1
  have hv : GluedStraight v x' y' :=
    hw.compatibleProfileReplacement hc hs (cw.compatibleProfileReplacement hs.le hF iv) (cx.compatibleProfileReplacement hs.le hG ix) (cy.compatibleProfileReplacement hs.le hH iy)
  rw [hl.evaluate_pair hw, hl.evaluate_pair hv]
  symm
  refine (b (C.left.eval x) (C.right.eval y)).trans ?_
  exact congrArg₂ (J.pairing l' n' m') (C.left.eval_inserted ix).symm (C.right.eval_inserted iy).symm

theorem compatibleActions (hl : AgreesOnStraight C D) (hJ : RespectsSeam P J) :
    RespectsPlateMoves P (leftBoundary s) (rightBoundary s) (s := outer s) D := by
  intro p q a t ht l n w
  obtain ⟨_, _, _, _, hv, _, e⟩ := classOf_eq_smul_gluedStraight C.rigid w
  filter_upwards [hl.accepts_seamSlide I hJ ht hv] with d h
  exact ⟨_, CornerRounding.lift t d true, fun _ _ _ hp =>
    accepts_change (I W) e (h _ _ _ hp)⟩

end AgreesOnStraight

end Excision.SeamIsotopy

namespace Excision.SeamIsotopy
open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open Skein.EnhancedSewing hiding chargeDifference
open Skein.FramedFamily hiding derivAt
open Skein.BallGerm Skein.CylinderMovie Skein.PhasedTangle Skein Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.BoundaryAction
open Skein.PrismEvaluation (SmoothProbe PointedManifold)

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
  {s : Manifold.Collars.CornerCut W}

variable [HasMovieOperations] {r : PhasedCategories} {R : FilmEvaluation K r}
variable {P : GradedEvaluation R} {B : GluingAdjoints r}
variable {HL : Morita.LeftModule (r.C (boundarySite h s.L))}
  {HR : Morita.LeftModule (r.C (boundarySite h s.R))}
variable {J : SewnModule B (round s).toCutTriple HL HR}

variable [IsotopyAndCompression] [BallRealization]

theorem exists_sealEvaluation (P : GradedEvaluation R)
    (J : SewnModule B (round s).toCutTriple HL HR)
    (g : GenerationLaws K B.gluing) (hJ : RespectsSeam P J)
    (left : FillingEvaluation R s.L HL) (right : FillingEvaluation R s.R HR) :
    Nonempty (EnhancedSewing.CutEvaluation (round s) left right J) := by
  refine sealEvaluations P J g (fun C => ?_) left right
  obtain ⟨D, h⟩ :=
    PieceEvaluations.exists_seamEvaluation (g.movieAction _) C.straightIsotopyInvariant
  exact ⟨D, h, h.pieceActions (g.movieAction _), h.compatibleActions (g.movieAction _) hJ⟩

def pasteLaw (P : GradedEvaluation R) (S : Sewing r) (g : GenerationLaws K S.gluing)
    (hinge : ∀ (W : Manifold.Collars.CompactPiece 3) (s : Manifold.Collars.CornerCut W)
        (h : PhaseMode)
      (A : Morita.LeftModule (r.C (boundarySite h s.L))) (B : Morita.LeftModule
          (r.C (boundarySite h s.R))),
        RespectsSeam P (S.sewModules (round s).toCutTriple A B)) :
    SewingLaw R S where
  boundaryCuts s := round s
  paste left right := (exists_sealEvaluation P _ g (hinge _ _ _ _ _) left right).some

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

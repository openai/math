import OAI.Geometry.ExoticSphere.Excision.HeightPaths
import OAI.Geometry.ExoticSphere.Excision.StraightEvaluation

/-!
The movie between two regular heights compares the lists of labels on either side of the cut.
-/

/-! ## The slots in a two-cut comparison -/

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

variable {d e : OpenUnit} {t : Bool → Band}

abbrev SeamCylinder (s : Manifold.Collars.CornerCut W) :=
  CylinderMovie.cylinder s.seam.toCollaredPiece

abbrev SeamCylinderField (s : Manifold.Collars.CornerCut W) := Field (SeamCylinder s).toOpenManifold

def cylinderPlacement (s : Manifold.Collars.CornerCut W) (i : Bool) (δ : OpenUnit) :
    Manifold.Collars.OrientedEmbedding (SeamCylinder s) (Interior W) where
  f := collar s ∘ Prod.map id (collarHeight i δ)
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withOpenInterval _) _ _
    rw [Manifold.Orientation.withOpenInterval_eq]
    exact ((Manifold.Orientation.PreservesOrientation.identity _).prod
        (collarHeight_positive i δ)).comp (positive_collar s)
  inj := (collar_inj s).comp (injective_id.prodMap (collarHeight_strict i δ).injective)

lemma cylinderPlacement_pieceInterior (s : Manifold.Collars.CornerCut W) (i : Bool) (δ : OpenUnit) :
    range (cylinderPlacement s i δ).f ⊆ pieceInterior s i := by
  rintro _ ⟨x, rfl⟩
  exact collar_pieceInclusion s x.1 i (CollarContraction.pull _ _)

namespace HeightPath

variable (q : HeightPath t)

def cylinderMap (q : HeightPath t) (s : Manifold.Collars.CornerCut W) :
    (SeamCylinder s).X → W.toCollaredPiece.inside.X :=
  collar s ∘ Prod.map id q.run

lemma constant_near_start : ∀ᶠ u in startFilter, q.run =ᶠ[𝓝 u] fun _ => t false := by
  filter_upwards [tendsto_comap.eventually (q.constant_below le_rfl).eventually_nhds]
    with x h
  exact ((continuous_subtype_val.tendsto x).eventually h).mono fun _ hz => Subtype.ext hz

lemma constant_near_end : ∀ᶠ u in endFilter, q.run =ᶠ[𝓝 u] fun _ => t true := by
  filter_upwards [tendsto_comap.eventually (q.constant_above le_rfl).eventually_nhds]
    with x h
  exact ((continuous_subtype_val.tendsto x).eventually h).mono fun _ hz => Subtype.ext hz

end HeightPath

namespace SliceInterpolation

variable (g : SliceInterpolation d e t) (s : Manifold.Collars.CornerCut W)

abbrev retimeAmbient (δ : BoundedWidth e) (i : Bool) :=
  reparametrizeCollar s (g.timeMap δ i)

def retimePiece (i : Bool) := g.retimeAmbient s (top e) i ∘ (pieceInclusion s i).f

lemma speeds (δ : BoundedWidth e) (i : Bool) :
    CollarReparam d (g.timeMap δ i) := (g.collarPause δ i).collarReparam

lemma retimeAmbient_pieceInclusion (δ : BoundedWidth e) (i : Bool) :
    g.retimeAmbient s δ i ∘ (pieceInclusion s i).f = g.retimePiece s i := by
  funext x
  change reparametrizeCollar s _ _ = reparametrizeCollar s _ _
  by_cases h : (pieceInclusion s i).f x ∈ range (collar s)
  · obtain ⟨⟨z, u⟩, hz⟩ := h
    obtain ⟨v, rfl⟩ := (collar_pieceInclusion_iff s z u i).mp ⟨x, hz.symm⟩
    rw [← hz, reparametrizeCollar_collar, reparametrizeCollar_collar]
    erw [g.short δ i (top e)]
  rw [reparametrizeCollar_off h, reparametrizeCollar_off h]

lemma retime_long (δ : BoundedWidth e) (i : Bool) :
    g.retimeAmbient s δ (!i) ∘ (cylinderPlacement s i δ.val).f = g.heightPath.cylinderMap s := by
  funext z
  exact (reparametrizeCollar_collar ..).trans (congrArg (fun u => collar s (z.1, u))
    (g.long_collarHeight δ i z.2))

lemma retime_short (δ : BoundedWidth e) (i : Bool) :
    g.retimeAmbient s δ i ∘ (cylinderPlacement s i δ.val).f =
      collar s ∘ sliceInclusion s (t i) ∘ Prod.fst := by
  funext z
  exact (reparametrizeCollar_collar ..).trans (congrArg (fun u => collar s (z.1, u))
    (g.short_collarHeight δ i z.2))

lemma retime_same (δ : BoundedWidth e) (i : Bool) {x}
    (hx : x ∈ pieceInterior s i) (hn : x ∉ range (cylinderPlacement s i δ.val).f) :
    g.retimeAmbient s δ i =ᶠ[𝓝 x] g.retimeAmbient s δ (!i) := by
  by_cases h : x ∈ range (collar s)
  swap
  · have h' : x ∉ slab s (closedBand d) := fun hx => h (image_subset_range _ _ hx)
    exact ((g.speeds δ i).locally_id h').trans ((g.speeds δ (!i)).locally_id h').symm
  obtain ⟨⟨z, r⟩, rfl⟩ := h
  have hr : r ∉ SeamIsotopy.openBand δ.val := by
    rintro ⟨hl, hu⟩
    obtain ⟨v, rfl⟩ := (collar_pieceInclusion_iff s z r i).mp hx
    have hv : v < δ.val := (depth_abs i v).symm.trans_lt (abs_lt.mpr ⟨hl, hu⟩)
    obtain ⟨u, he⟩ := (collarHeight_range i δ.val).ge ⟨v, hv, rfl⟩
    exact hn ⟨(z, u), congrArg (fun y => collar s (z, y)) he⟩
  rw [← (collar_emb s).map_nhds_eq]
  apply eventually_map.mpr
  filter_upwards [(continuous_snd.tendsto (z, r)).eventually (g.same δ i (!i) hr)]
    with y hy
  rw [retimeAmbient, retimeAmbient, reparametrizeCollar_collar, reparametrizeCollar_collar, hy]

end SliceInterpolation

open SliceInterpolation

variable {c : Gluing} {p : Marks h s} {l : LeftTangle s p} {n : RightTangle s p}

structure RegularSliceComparison (d e : OpenUnit) (w : Sheet K (whole c l n)) (t : Bool → Band)
    extends SliceInterpolation d e t where
  rigid : c.PreservesSeam
  productBoundaryCollar : ProductBoundaryCollar c l n d
  inside (i) : t i ∈ SeamIsotopy.openBand d
  regular (i) : RegularSlice s w.val (t i)

variable {w : Sheet K (whole c l n)}

lemma regularSliceComparison (hc : c.PreservesSeam) (hd : ProductBoundaryCollar c l n d)
    (ht : ∀ i, t i ∈ SeamIsotopy.openBand d) (lt : t false < t true)
    (hr : ∀ i, RegularSlice s w.val (t i)) :
    ∃ e, Nonempty (RegularSliceComparison d e w t) :=
  let ⟨e, he⟩ := exists_lt d
  let ⟨g⟩ := sliceInterpolation he ht lt
  ⟨e, g, hc, hd, ht, hr⟩

abbrev stillField (m : SeamTangle s p) := still (decoratedTangle m)

lemma still_representsSlice {m : SeamTangle s p} {r : Band}
    (h : RepresentsSlice m w.val r) :
    stillField m = gaugePull (SeamCylinder s).toOpenManifold
      (collar s ∘ sliceInclusion s r ∘ Prod.fst) 1 w.val.field := by
  funext x
  rw [stillField, still, ←h,
    sliceField, restrictSlice, BoundaryAction.through smoothAt_fst (put_smoothAt ..)]
  exact BoundaryAction.through ((put_smoothAt ..).comp smoothAt_fst)
    (collar_localDiffeo ..).smoothAt _

namespace RegularSliceComparison

variable (q : RegularSliceComparison d e w t)

def sliceTangle (i : Bool) : SeamTangle s p :=
  ((q.regular i).representsSlice q.productBoundaryCollar (openBand_closedBand (q.inside i))).choose

lemma representsSlice (i : Bool) : RepresentsSlice (q.sliceTangle i) w.val (t i) :=
  ((q.regular i).representsSlice q.productBoundaryCollar (openBand_closedBand
        (q.inside i))).choose_spec

def movieField : SeamCylinderField s :=
  gaugePull (SeamCylinder s).toOpenManifold (q.heightPath.cylinderMap s) 1 w.val.field

lemma movie_sits (i : Bool) {u} (hu : q.heightPath.run =ᶠ[𝓝 u] fun _ => t i)
    (x) :
    q.movieField (x, u) = stillField (q.sliceTangle i) (x, u) := by
  rw [still_representsSlice (q.representsSlice i)]
  exact gaugePull_germ _
    (((continuous_snd.tendsto (x, u)).eventually hu).mono fun z hz =>
      congrArg (fun r => collar s (z.1, r)) hz) rfl

lemma movie_collars :
    EndCondition (decoratedTangle (q.sliceTangle false)) (decoratedTangle (q.sliceTangle true))
      q.movieField where
  initialSlice := q.heightPath.constant_near_start.mono fun _ hu => q.movie_sits false hu
  finalSlice := q.heightPath.constant_near_end.mono fun _ hu => q.movie_sits true hu
  off := by
    filter_upwards [q.productBoundaryCollar.agreesWithSlice (sheet_uniformBoundaryCollar w
          (univ : Set Unit))]
      with x hx u
    let f : (SeamCylinder s).X → (SeamCollar s).X :=
      Prod.map (@id (seamInterior s).X) q.heightPath.run
    have h : SmoothAt (SeamCylinder s).toOpenManifold (SeamCollar s) f (x, u) :=
      smoothAt_fst.pair ((q.heightPath.smoothAt _).comp smoothAt_snd)
    have hu := q.heightPath.between u
    calc
      _ = gaugePull (SeamCylinder s).toOpenManifold f 1 (collarField s w.val.field) (x, u) :=
        (BoundaryAction.through h (collar_localDiffeo ..).smoothAt _).symm
      _ = gaugePull (SeamCylinder s).toOpenManifold f 1 (extendSlice s (sliceField s w.val.field (t false))) (x, u) :=
        gaugePull_mono (hx () trivial _ (openBand_closedBand (q.inside false)) _
          ⟨(q.inside false).1.le.trans hu.1, hu.2.trans (q.inside true).2.le⟩)
      _ = _ := by rw [q.representsSlice false]; exact BoundaryAction.through h smoothAt_fst _

def sliceEvaluation (δ : BoundedWidth e) (i : Bool) : SliceEvaluation d w (t i) :=
  let h := (q.admissibleReparam δ i q.regular).retime q.productBoundaryCollar
  ⟨q.inside i, q.regular i, q.sliceTangle i, q.representsSlice i, q.collarPause δ i, q.holds δ i,
      h.choose, h.choose_spec⟩

abbrev retimedSheet (δ : BoundedWidth e) (i : Bool) := (q.sliceEvaluation δ i).output

lemma retimed (δ : BoundedWidth e) (i : Bool) :
    Retimed s d (q.timeMap δ i) w.val (q.retimedSheet δ i).val :=
  (q.sliceEvaluation δ i).retimed

lemma straight (δ : BoundedWidth e) (i : Bool) :
    SeamIsotopy.Straight (q.sliceTangle i) (q.retimedSheet δ i).val :=
  (q.sliceEvaluation δ i).straight

lemma cast_peel (δ : BoundedWidth e) (i : Bool) {V : Manifold.Collars.OrientedManifold 4}
    (f : Manifold.Collars.OrientedEmbedding V (Interior W)) {a : GermDiagram K V}
    (ha : Restriction f.f 1 (q.retimedSheet δ i).val a) :
    Restriction (q.retimeAmbient s δ i ∘ f.f) 1 w.val a := by
  have r := q.retimed δ i
  have k :=
    r.peel.comp (r.toAdmissibleReparam.admissible_pullback w.thick) ha
      (fun z => (place_here _ z).smoothAt)
  rw [mul_one] at k
  exact k

lemma cast_field (δ : BoundedWidth e) (i : Bool) {V : Manifold.Collars.OrientedManifold 4}
    (f : Manifold.Collars.OrientedEmbedding V (Interior W)) :
    gaugePull V.toOpenManifold f.f 1 (q.retimedSheet δ i).val.field =
      gaugePull V.toOpenManifold (q.retimeAmbient s δ i ∘ f.f) 1 w.val.field := by
  rw [←(q.retimed δ i).field]
  exact funext fun x => BoundaryAction.through (place_here f x).smoothAt
    ((q.speeds δ i).smooth ..) _

def pieceSheet (i : Bool) : Sheet K (pieceBoundary c l n (q.sliceTangle i) i) :=
  (q.straight (top e) i).half q.rigid i

lemma pieceSheet_peel (i : Bool) :
    Restriction (q.retimePiece s i) 1 w.val (q.pieceSheet i).val :=
  q.cast_peel _ i (pieceInclusion s i) ((q.straight _ i).split q.rigid i)

lemma pieceSheet_field (δ : BoundedWidth e) (i : Bool) :
    halfField s i (q.retimedSheet δ i).val.field = (q.pieceSheet i).val.field := by
  rw [halfField, q.cast_field δ i (pieceInclusion s i), q.retimeAmbient_pieceInclusion]
  exact (q.pieceSheet_peel i).pull_mark

lemma short_field (δ : BoundedWidth e) (i : Bool) :
    gaugePull (SeamCylinder s).toOpenManifold (cylinderPlacement s i δ.val).f 1
      (q.retimedSheet δ i).val.field =
      stillField (q.sliceTangle i) := by
  rw [q.cast_field, q.retime_short]
  exact (still_representsSlice (q.representsSlice i)).symm

lemma movie_exists :
    ∃ a : WireMovie K (q.sliceTangle false) (q.sliceTangle true),
      Restriction (q.heightPath.cylinderMap s) 1 w.val a.val := by
  let δ := top e
  let i := false
  have hb := admissiblePullback_place (cylinderPlacement s i δ.val) (q.retimedSheet δ (!i)).thick
  have h := hb.isRestriction (q.retimedSheet δ (!i)).thick 1
  have k := q.cast_peel _ _ _ h
  rw [q.retime_long] at k
  refine ⟨⟨_, h.admissible hb (q.retimedSheet _ _).thick .refl, ?_⟩, k⟩
  rw [← k.pull_mark]
  exact q.movie_collars

def seamMovie : WireMovie K (q.sliceTangle false) (q.sliceTangle true) := q.movie_exists.choose

lemma seamMovie_peel : Restriction (q.heightPath.cylinderMap s) 1 w.val q.seamMovie.val :=
  q.movie_exists.choose_spec

lemma long_field (δ : BoundedWidth e) (i : Bool) :
    gaugePull (SeamCylinder s).toOpenManifold (cylinderPlacement s i δ.val).f 1
      (q.retimedSheet δ (!i)).val.field =
      q.seamMovie.val.field := by
  rw [q.cast_field, q.retime_long, q.seamMovie_peel.pull_mark]

lemma field_same (δ : BoundedWidth e) (i : Bool) {x}
    (hx : x ∈ pieceInterior s i) (hn : x ∉ range (cylinderPlacement s i δ.val).f) :
    (q.retimedSheet δ (!i)).val.field x = (q.retimedSheet δ i).val.field x := by
  rw [←(q.retimed δ _).field, ←(q.retimed δ i).field]
  exact gaugePull_germ _ (q.retime_same _ δ i hx hn).symm rfl

lemma avoidsLabels (δ : BoundedWidth e) (i : Bool) {x}
    (hx : x ∈ range (cylinderPlacement s i δ.val).f) :
    q.retimeAmbient s δ i x ∉ w.val.centers := by
  obtain ⟨z, rfl⟩ := hx
  change (q.retimeAmbient s δ i ∘ (cylinderPlacement s i δ.val).f) z ∉ _
  rw [q.retime_short]
  exact (q.regular i).noLabels _

end RegularSliceComparison
end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

/-! Signs in two-cut comparison. -/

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

open SliceInterpolation

variable {d e : OpenUnit} {t : Bool → Band}
variable {c : Gluing} {p : Marks h s} {l : LeftTangle s p} {n : RightTangle s p}
variable {w : Sheet K (whole c l n)}

open Manifold.TransverseHeight
open Skein.SeparatingCut (SignedPerm)

section

variable {U V X : Manifold.Collars.OrientedManifold 4}

abbrev mapLabels (V : Manifold.Collars.OrientedManifold 4) (f : U.X → V.X) (a : GermDiagram K U) :=
  a.labeledGerms.map (LabeledGerm.map _ f)

lemma mapLabels_comp (f : U.X → V.X) (g : V.X → X.X) (a : GermDiagram K U) :
    (mapLabels V f a).map (LabeledGerm.map _ g) = mapLabels X (g ∘ f) a := by
  rw [mapLabels, mapLabels, LabeledGerm.map_comp, List.map_map]

lemma mapLabels_germ {f g : U.X → V.X} {a : GermDiagram K U} {L} (ha : Admissible h L a)
    (e : ∀ y ∈ a.centers, f =ᶠ[𝓝 y] g) :
    mapLabels V f a = mapLabels V g a :=
  List.map_congr_left fun j hj => (ha.fits j hj).map_congr (e j.center ⟨j, hj, rfl⟩)

end

lemma listVia_seamCollar {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    {x y : DecoratedTangle b}
    (a : Movie K x y) {U : Manifold.Collars.OrientedManifold 4} (w : GermDiagram K U)
    {V : Manifold.Collars.OrientedManifold 4} (f : (CylinderMovie.cylinder M).X → V.X)
      (g : U.X → V.X) :
    SignedPerm LabeledGerm.gradeZ (mapLabels V f a.val ++ mapLabels V g w)
      (mapLabels V g w ++ mapLabels V f a.val) (CategoryTheory.BigradedDG.koszulSign
          (CylinderMovie.degree a) w.degree) := by
  have h := SignedPerm.block LabeledGerm.gradeZ (mapLabels V f a.val) (mapLabels V g w)
  unfold mapLabels at h
  rw [weight_mapLabeledGerm, weight_mapLabeledGerm, ←GermDiagram.degree_fst,
      ←GermDiagram.degree_fst] at h
  have ha : (CylinderMovie.degree a).1 = a.val.degree.1 := add_zero _
  rw [CategoryTheory.BigradedDG.koszulSign, ha]
  exact h

namespace RegularSliceComparison

variable (q : RegularSliceComparison d e w t)

abbrev movieLabels := mapLabels (Interior W) (q.heightPath.cylinderMap s) q.seamMovie.val

abbrev pieceLabels (i : Bool) := mapLabels (Interior W) (q.retimePiece s i) (q.pieceSheet i).val

abbrev placedMovieLabels (δ : BoundedWidth e) (i : Bool) :=
  mapLabels (Interior W) (cylinderPlacement s i δ.val).f q.seamMovie.val

def PermutesLabels (z) :=
  SignedPerm LabeledGerm.gradeZ w.val.labeledGerms (q.movieLabels ++ q.pieceLabels false ++
      q.pieceLabels true) z

lemma placedMovieLabels_map (δ : BoundedWidth e) (i : Bool) :
    (q.placedMovieLabels δ i).map (LabeledGerm.map _ (q.retimeAmbient s δ (!i))) =
      q.movieLabels := by
  rw [placedMovieLabels, mapLabels_comp, q.retime_long]

abbrev placedPieceLabels (i : Bool) := placedLabels s i (q.pieceSheet i).val

lemma placedPieceLabels_map (δ : BoundedWidth e) (i : Bool) :
    (q.placedPieceLabels i).map (LabeledGerm.map _ (q.retimeAmbient s δ i)) = q.pieceLabels i := by
  change (mapLabels (Interior W) (pieceInclusion s i).f _).map _ = _
  rw [mapLabels_comp, q.retimeAmbient_pieceInclusion]

lemma placedPieceLabels_map_other (δ : BoundedWidth e) (i : Bool) :
    (q.placedPieceLabels i).map (LabeledGerm.map _ (q.retimeAmbient s δ (!i))) =
      q.pieceLabels i := by
  change (mapLabels (Interior W) (pieceInclusion s i).f _).map _ = _
  rw [mapLabels_comp]
  unfold pieceLabels
  rw [← q.retimeAmbient_pieceInclusion s δ]
  refine mapLabels_germ (q.pieceSheet i).thick ?_
  rintro _ ⟨j, hj, rfl⟩
  have h : q.retimePiece s i j.center ∈ w.val.centers :=
    ⟨_, (q.pieceSheet_peel i).hit hj, by rw [LabeledGerm.center_map]⟩
  rw [← q.retimeAmbient_pieceInclusion s δ] at h
  exact ((q.retime_same s δ i ⟨j.center, rfl⟩
    (fun e => q.avoidsLabels δ i e h)).symm).comp_tendsto
      ((pieceInclusion s i).embedding.continuous.tendsto _)

lemma range_pieceLabels (δ : BoundedWidth e) (i : Bool) :
    q.pieceLabels i = ((q.retimedSheet δ i).val.marked (pieceInterior s i)).map
      (LabeledGerm.map _ (q.retimeAmbient s δ i)) := by
  have r := q.retimed δ i
  exact ((q.pieceSheet_peel i).labeledGerms.trans
    (congrArg w.val.marked (by rw [←q.retimeAmbient_pieceInclusion s δ,range_comp])))
    |>.trans (r.peel.mark_image (r.toAdmissibleReparam.admissible_pullback w.thick) (pieceInterior s i)).symm

lemma range_movieLabels (δ : BoundedWidth e) (i : Bool) :
    q.movieLabels = ((q.retimedSheet δ (!i)).val.marked (range (cylinderPlacement s i δ.val).f)).map
      (LabeledGerm.map _ (q.retimeAmbient s δ (!i))) := by
  have r := q.retimed δ (!i)
  exact (q.seamMovie_peel.labeledGerms.trans
    (congrArg w.val.marked (by rw [←q.retime_long s δ i,range_comp])))
    |>.trans (r.peel.mark_image (r.toAdmissibleReparam.admissible_pullback w.thick) _).symm

abbrev outsideCylinder (s : Manifold.Collars.CornerCut W) (δ : BoundedWidth e) (i : Bool) :=
  pieceInterior s i \ range (cylinderPlacement s i δ.val).f

lemma range_pieceLabels_other (δ : BoundedWidth e) (i : Bool) :
    q.pieceLabels i = ((q.retimedSheet δ (!i)).val.marked (outsideCylinder s δ i)).map
      (LabeledGerm.map _ (q.retimeAmbient s δ (!i))) := by
  have r := q.retimed δ (!i)
  refine (q.pieceSheet_peel i).labeledGerms.trans ((Algebra.KoszulSign.restrict_congr ?_).trans
    (r.peel.mark_image (r.toAdmissibleReparam.admissible_pullback w.thick) _).symm)
  intro j hj
  change j.center ∈ range (q.retimePiece s i) ↔ j.center ∈ q.retimeAmbient s δ
    (!i) '' outsideCylinder s δ i
  rw [←q.retimeAmbient_pieceInclusion s δ, range_comp]
  constructor
  · rintro ⟨x, hx, h⟩
    have hn : x ∉ range (cylinderPlacement s i δ.val).f :=
      fun hx => q.avoidsLabels δ i hx ⟨j, hj, h⟩
    exact ⟨x, ⟨hx, hn⟩, (q.retime_same s δ i hx hn).eq_of_nhds.symm.trans h⟩
  · rintro ⟨x, ⟨hx, hn⟩, h⟩
    exact ⟨x, hx, (q.retime_same s δ i hx hn).eq_of_nhds.trans h⟩

lemma exists_permutationSign : ∃ z, q.PermutesLabels z := by
  let δ := top e
  let a := (q.retimedSheet δ true).val
  let S := range (cylinderPlacement s false δ.val).f
  have hp :
      a.labeledGerms.Perm (a.marked S ++ a.marked (outsideCylinder s δ false) ++ a.marked
          (pieceInterior s true)) :=
    (permutationSign_pieceLabels (q.straight δ true).noLabels).perm.trans
      (((Algebra.KoszulSign.signedPerm_relativeSign LabeledGerm.gradeZ a.labeledGerms
        (preimage_mono (f := LabeledGerm.center) (cylinderPlacement_pieceInterior s false δ.val))).perm.trans
          List.perm_append_comm).append_right _)
  apply SignedPerm.of_perm
  rw [q.range_pieceLabels_other δ false, q.range_movieLabels δ false, q.range_pieceLabels δ true]
  erw [← List.map_append, ← List.map_append, ← (q.retimed δ true).pins]
  exact hp.map _

variable {z : ℂ}

lemma via_high (hz : q.PermutesLabels z) (δ : BoundedWidth e) :
    SignedPerm LabeledGerm.gradeZ (q.retimedSheet δ true).val.labeledGerms
      (q.placedMovieLabels δ false ++ q.placedPieceLabels false ++ q.placedPieceLabels true) z := by
  refine (q.retimed δ true).via w.thick ?_
  rw [List.map_append, List.map_append]
  exact Eq.mpr (congrArg (fun L => SignedPerm LabeledGerm.gradeZ _ L _)
    (congrArg₂ (· ++ ·)
      (congrArg₂ (· ++ ·) (q.placedMovieLabels_map δ false) (q.placedPieceLabels_map_other δ false))
      (q.placedPieceLabels_map δ true))) hz

abbrev interchangeSign :=
  CategoryTheory.BigradedDG.koszulSign (CylinderMovie.degree q.seamMovie)
    (q.pieceSheet false).val.degree

lemma via_low (hz : q.PermutesLabels z) (δ : BoundedWidth e) :
    SignedPerm LabeledGerm.gradeZ (q.retimedSheet δ false).val.labeledGerms
      (q.placedPieceLabels false ++ (q.placedMovieLabels δ true ++ q.placedPieceLabels true))
      (z * q.interchangeSign) := by
  refine (q.retimed δ false).via w.thick ?_
  rw [← List.append_assoc, List.map_append, List.map_append]
  refine Eq.mpr (congrArg (fun L => SignedPerm LabeledGerm.gradeZ _ L _)
    (congrArg₂ (· ++ ·)
      (congrArg₂ (· ++ ·) (q.placedPieceLabels_map δ false) (q.placedMovieLabels_map δ true))
      (q.placedPieceLabels_map_other δ true))) ?_
  exact SignedPerm.trans hz ((listVia_seamCollar q.seamMovie (q.pieceSheet false).val _
        _).suffixWith _)

end RegularSliceComparison

end Excision.SeamIsotopy

end

end OAI.Geometry.ExoticSphere

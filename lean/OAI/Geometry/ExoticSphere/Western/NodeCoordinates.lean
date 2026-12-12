import OAI.Geometry.ExoticSphere.Decomposition.FillingCharts
import OAI.Geometry.ExoticSphere.Decomposition.PageBoundaries
import OAI.Geometry.ExoticSphere.Western.BranchProfile

/-!
The product and cable pieces meet at a torus. Their coordinates describe the change in cusp angle
and angular position across the node.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Western.PageCharts.Coordinates
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
open Manifold.PlanarIsotopy hiding liftAngle
open Skein.FramedCurve
open PageFibration PageFibration.PuncturedDisk

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing Lattice.AttachingRegions
open Decomposition.Seams hiding fiberAction
open Decomposition.Western
open Decomposition.Western hiding pantsVertex cablePiece

abbrev pageInterior (c) := (filledPage c).toCollaredPiece.inside

variable (c : Bool)

def unfilledRegion : Set (pageInterior c).X := range (fillingInclusion c).inside

abbrev productInclusion := (vertexGluing c).L.inside

abbrev cableInclusion := (vertexGluing c).R.inside

def nodeTorus (x : Angles) := (vertexGluing c).bicollar (x, 0)

lemma cableInclusion_away (v x) :
    (vertexGluing c).L.point x ≠ (filledPage c).body.inner.f (cableInclusion c v) := by
  intro h
  obtain ⟨y, -, k⟩ :=
    ((vertexGluing c).intersect_iff _ _).mp (h.trans ((vertexGluing c).R.formula v))
  exact (cablePiece c).body.inner_not_boundary v ⟨_, k⟩

lemma productInclusion_away (u x) :
    (filledPage c).body.inner.f (productInclusion c u) ≠ (vertexGluing c).R.point x := by
  intro h
  obtain ⟨y, k, -⟩ :=
    ((vertexGluing c).intersect_iff _ _).mp (((vertexGluing c).L.formula u).symm.trans h)
  exact (pantsVertex c).body.inner_not_boundary u ⟨_, k⟩

lemma productInclusion_cableInclusion (u v) : productInclusion c u ≠ cableInclusion c v :=
  fun h => productInclusion_away c u _ ((congrArg _ h).trans ((vertexGluing c).R.formula v))

lemma nodeTorus_left (x) : (filledPage c).body.inner.f (nodeTorus c x) =
    (vertexGluing c).L.point ((pantsVertex c).body.collar.boundary (pantsGluingChart c x)) := by
  rw [nodeTorus, ← Band.neg_zero]
  exact (vertexGluing c).neg x 0

lemma nodeTorus_right (x) : (filledPage c).body.inner.f (nodeTorus c x) =
    (vertexGluing c).R.point ((cablePiece c).body.collar.boundary (cableGluingChart c x)) := by
  rw [nodeTorus, ← Band.pos_zero]
  exact (vertexGluing c).pos x 0

lemma nodeTorus_productInclusion (x u) : nodeTorus c x ≠ productInclusion c u :=
  fun h => productInclusion_away c u _ (h ▸ nodeTorus_right c x)

lemma nodeTorus_cableInclusion (x v) : nodeTorus c x ≠ cableInclusion c v :=
  fun h => cableInclusion_away c v _ (h ▸ (nodeTorus_left c x).symm)

lemma primary_legs : ∀ c i, i = pantsGluingLeg c ∨ ∃ j, i = pantsOuterLeg c j := by decide

lemma cable_legs : ∀ c i, i = cableGluingLeg c ∨ i = cableOuterLeg c := by decide

lemma mem_piece_or_node (w : (pageInterior c).X) :
    w ∈ range (productInclusion c) ∨ w ∈ range (cableInclusion c) ∨ w ∈ range (nodeTorus c) := by
  have i := (filledPage c).body.inner.open_emb.injective
  rcases (vertexGluing c).cover ((filledPage c).body.inner.f w) with ⟨v,e⟩|⟨v,e⟩
  · rcases (pantsVertex c).body.inner_or_boundary v with ⟨u,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨u, i (((vertexGluing c).L.formula u).trans e)⟩
    obtain ⟨k, x, rfl⟩ := (legCharts _).chart_cover y
    rcases primary_legs c k with rfl|⟨j,rfl⟩
    · obtain ⟨a, rfl⟩ := (TorusMatrix.shear (-fiberTwist c)).diffeomorph.surjective x
      exact .inr (.inr ⟨a, i ((nodeTorus_left c a).trans e)⟩)
    exact ((filledPage c).body.inner_not_boundary w ⟨_, (cuffP c j x 0).symm.trans e⟩).elim
  rcases (cablePiece c).body.inner_or_boundary v with ⟨u,rfl⟩|⟨y,rfl⟩
  · exact .inr (.inl ⟨u, i (((vertexGluing c).R.formula u).trans e)⟩)
  obtain ⟨k, x, rfl⟩ := (legCharts _).chart_cover y
  rcases cable_legs c k with rfl|rfl
  · obtain ⟨a, rfl⟩ := (cableMatrix c).diffeomorph.surjective x
    exact .inr (.inr ⟨a, i ((nodeTorus_right c a).trans e)⟩)
  exact ((filledPage c).body.inner_not_boundary w ⟨_, (cuffQ c x 0).symm.trans e⟩).elim

lemma unfilledRegion_B (w : (pageInterior false).X) : w ∈ unfilledRegion false := ⟨w, rfl⟩

lemma complement_C_iff_mem_solid (w : (pageInterior true).X) :
    w ∉ unfilledRegion true ↔ (filledPage true).body.inner.f w ∈ range solidFilling.R.point := by
  constructor
  · intro h
    rcases solidFilling.cover ((filledPage true).body.inner.f w) with ⟨v,e⟩|q; swap; exact q
    rcases (unfilledPage true).body.inner_or_boundary v with ⟨u,rfl⟩|⟨⟨i,x⟩,rfl⟩
    · exact (h ⟨u, (filledPage true).body.inner.open_emb.injective
        (((fillingInclusion true).formula u).trans e)⟩).elim
    change Fin 4 at i
    induction i using Fin.cases with
    | zero =>
      obtain ⟨a, rfl⟩ := Surgery.fillingShear.diffeomorph.surjective x
      exact ⟨_, (solidFilling.gluing.commutes a).symm.trans e⟩
    | succ k =>
      exact ((filledPage true).body.inner_not_boundary w ⟨_,
            (fillingInclusion_cuff true k x 0).symm.trans e⟩).elim
  rintro ⟨x, e⟩ ⟨u, rfl⟩
  obtain ⟨a, p, -⟩ :=
    (solidFilling.intersect_iff _ _).mp (((fillingInclusion true).formula u).symm.trans e.symm)
  exact (unfilledPage true).body.inner_not_boundary u ⟨_, p⟩

def solidInCable (x : SolidTorus.Space) := (FillingChart.chart c).f (FillingChart.capModel x)

lemma solidInCable_cap (x) :
    (filledPage true).body.inner.f (cableInclusion true (solidInCable true x)) =
      solidFilling.R.point (reverseLongitude x) := by
  rw [cableInclusion, (vertexGluing true).R.formula, solidFilling_cap_C]
  exact congrArg _ (FillingChart.chart_cap true x)

lemma outside_solid (w : (pageInterior true).X) :
    w ∉ unfilledRegion true ↔ w ∈ range (cableInclusion true ∘ solidInCable true) := by
  rw [complement_C_iff_mem_solid]
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨x, rfl⟩ := reverseLongitude.surjective x
    exact ⟨x, (filledPage true).body.inner.open_emb.injective ((solidInCable_cap x).trans h)⟩
  rintro ⟨x, rfl⟩
  exact ⟨_, (solidInCable_cap x).symm⟩

lemma productInclusion_mem (u) : productInclusion c u ∈ unfilledRegion c := by
  cases c; exact unfilledRegion_B _
  by_contra h
  obtain ⟨x, e⟩ := (outside_solid _).mp h
  exact productInclusion_cableInclusion _ _ _ e.symm

lemma nodeTorus_mem (x) : nodeTorus c x ∈ unfilledRegion c := by
  cases c; exact unfilledRegion_B _
  by_contra h
  obtain ⟨y, e⟩ := (outside_solid _).mp h
  exact nodeTorus_cableInclusion _ _ _ e.symm

lemma fillingRadius_le (x : SolidTorus.Space) :
    ‖(FillingChart.capModel x).2.val‖ ≤ FillingChart.radius 0 := by
  change ‖FillingChart.conjugateScale _‖ ≤ _
  rw [FillingChart.conjugateScale_norm]
  exact mul_le_of_le_one_right (FillingChart.radius_pos 0).le
    ((mem_closedUnitDisk _).mp x.2.property)

lemma cableInclusion_iff (v) :
    cableInclusion true v ∈ unfilledRegion true ↔ v ∈
      range (unfilledPart (cableVertex true)).inside := by
  rw [raw_fill]
  constructor
  · intro h
    apply (FillingChart.capModel_fill_cover true v).resolve_right
    rintro ⟨x, rfl⟩
    exact (outside_solid _).mpr ⟨x, rfl⟩ h
  rintro ⟨y, rfl⟩
  by_contra h
  obtain ⟨x, e⟩ := (outside_solid _).mp h
  exact FillingChart.chart_unfilled true _ (fillingRadius_le x) ⟨y,
      (vertexGluing true).R.inj e.symm⟩

lemma cableInclusion_mem (y) :
    cableInclusion c ((unfilledPart (cableVertex c)).inside y) ∈ unfilledRegion c := by
  cases c
  · exact unfilledRegion_B _
  exact (cableInclusion_iff _).mpr ⟨_, rfl⟩

def cuspPhase : Circle := if c then -1 else 1

def unfilledAngle (v : (unfilledPage c).X) := (cuspPhase c)⁻¹ * v.val.1

def cuspAngle (w : (pageInterior c).X) :=
  extend (fillingInclusion c).point (unfilledAngle c) (fun _ => (1 : Circle))
    ((filledPage c).body.inner.f w)

lemma cuspAngle_of {w} {v} (h : (fillingInclusion c).point v = (filledPage c).body.inner.f w) :
    cuspAngle c w = unfilledAngle c v :=
by
  rw [cuspAngle, ← h]
  exact (fillingInclusion c).emb.injective.extend_apply _ _ v

lemma angle_unfilled (x) :
    cuspAngle c ((fillingInclusion c).inside x) = (cuspPhase c)⁻¹ * (interiorCoords c x).1 :=
  cuspAngle_of c ((fillingInclusion c).formula x).symm

lemma cuspAngle_B (w) :
    SmoothAt (pageInterior false).toOpenManifold smoothCircle (cuspAngle false) w := by
  rw [show cuspAngle false = fun w => (cuspPhase false)⁻¹ * (interiorCoords false w).1 from
    funext (angle_unfilled false)]
  exact (smoothAt_const (B := smoothCircle) _).mulCirc
    ((smoothAt_of_preservesOrientation ((interiorCoords_pos false).pointwise _)).postSmoothAt smoothAt_fst)

lemma angle_product {w} (v) (h : (filledPage c).body.inner.f w =
    (vertexGluing c).L.point ((unfilledPart (pantsIndex c)).point v)) :
    cuspAngle c w = (cuspPhase c)⁻¹ * v.1 := by
  cases c
  · exact cuspAngle_of false ((fillingInclusion_pantsVertex_B v).trans h.symm)
  exact cuspAngle_of true ((fillingInclusion_pantsVertex_C v).trans h.symm)

/-- Cusp coordinate on Q raw, before phase shift. -/
def cableAngle : (c : Bool) → CircleProduct.Space (pants (cableVertex c)) → Circle
  | true => Prod.fst
  | false => fun v => (CuspB.includeCable v).1

lemma angle_cable {w} (v) (h : (filledPage c).body.inner.f w =
    (vertexGluing c).R.point ((unfilledPart (cableVertex c)).point v)) :
    cuspAngle c w = (cuspPhase c)⁻¹ * cableAngle c v := by
  cases c
  · exact cuspAngle_of false ((fillingInclusion_cablePiece_B v).trans h.symm)
  exact cuspAngle_of true ((fillingInclusion_cablePiece_C v).trans h.symm)

lemma cuspAngle_productInclusion (v) :
    cuspAngle c (productInclusion c ((unfilledPart (pantsIndex c)).inside v)) =
    (cuspPhase c)⁻¹ * ((baseBody _).inner.f v).1 :=
  angle_product c _ (((vertexGluing c).L.formula _).trans
    (congrArg _ ((unfilledPart (pantsIndex c)).formula v)))

lemma cuspAngle_cableInclusion (v) :
    cuspAngle c (cableInclusion c ((unfilledPart (cableVertex c)).inside v)) =
    (cuspPhase c)⁻¹ * cableAngle c ((baseBody _).inner.f v) :=
  angle_cable c _ (((vertexGluing c).R.formula _).trans
    (congrArg _ ((unfilledPart (cableVertex c)).formula v)))

lemma cableAngle_turn (y : Circle) (p) :
    cableAngle false (y, p) = y^2 * cableAngle false (1, p) := by
  have h := congrArg Prod.fst (CuspB.CableAction.includeCable_equivariant y (1, p))
  change cableAngle false (y*1, p) = Squaring.circleSquare y * cableAngle false (1, p) at h
  simpa [Squaring.circleSquare, sq] using h

lemma cableAngle_zero (x : Angles) (t) :
    cableAngle false (CircleProduct.collar _ 0 x t) = x.1^2 := by
  refine (congrArg Prod.fst (RotatingPants.Profile.embed_puncture true CuspB.cableProfile x
        t)).trans ?_
  change Squaring.circleSquare x.1 = _
  simp [Squaring.circleSquare, sq]

lemma cuspAngle_solidInCable (x) :
    cuspAngle false (cableInclusion false (solidInCable false x)) = x.1 := by
  have e := cuspAngle_of false ((fillingInclusion_solid_B x).trans
    (((vertexGluing false).R.formula _).trans (congrArg _ (FillingChart.chart_cap false x))).symm)
  exact e.trans (show (1 : Circle)⁻¹ * x.1 = _ by simp)

def cableCoords : Bool → Angles → Angles
  | false, (x,y) => (y,x / y^2)
  | true, (x,y) => (x,x / y)

lemma cableCoords_turn (a : Angles) :
    (TorusMatrix.shear (twistNumbers (cableVertex c) 2)).act ((cableMatrix c).act a) =
      cableCoords c a := by
  obtain ⟨x, y⟩ := a
  rw [cableMatrix_eq, TorusMatrix.shear_act]
  cases c
  · change (y * _ ^ (0 : ℤ), _) = _
    simp [cableCoords, fiberTwist, div_eq_mul_inv]
  · change (y * _ ^ (1 : ℤ), _) = _
    simp [cableCoords, fiberTwist, div_eq_mul_inv]

lemma cableCoords_B (a : Angles) : cableCoords false a = CuspB.nodeMatrix.act a := by
  rw [← cableCoords_turn, ← TorusMatrix.mul_act]
  rfl

lemma cableAngle_tip (a : Angles) (t) :
    cableAngle c (CircleProduct.collar _ 2 (cableCoords c a) t) = a.1 := by
  cases c
  · rw [cableCoords_B]
    exact congrArg Prod.fst (CuspB.includeCable_node a t)
  · rfl

lemma product_collar (a t) :
    (pantsVertex c).body.collar.map (pantsGluingChart c a, t) =
      (unfilledPart (pantsIndex c)).point (CircleProduct.collar _ 2 a t) := by
  cases c
  · rw [pInB]; rfl
  rw [pInC]; rfl

lemma cable_collar (a t) :
    (cablePiece c).body.collar.map (cableGluingChart c a, t) =
      (unfilledPart (cableVertex c)).point (CircleProduct.collar _ 2 (cableCoords c a) t) := by
  refine (cableGluingChart_raw c a t).trans ?_
  rw [← cableCoords_turn]
  cases c <;> rfl

lemma node_negative (a t) :
    (filledPage c).body.inner.f ((vertexGluing c).bicollar (a, Band.neg t)) =
      (vertexGluing c).L.point ((unfilledPart (pantsIndex c)).point
          (CircleProduct.collar _ 2 a t)) :=
  ((vertexGluing c).neg a t).trans (congrArg _ (product_collar c a t))

lemma node_positive (a t) :
    (filledPage c).body.inner.f ((vertexGluing c).bicollar (a, Band.pos t)) =
      (vertexGluing c).R.point ((unfilledPart (cableVertex c)).point
        (CircleProduct.collar _ 2 (cableCoords c a) t)) :=
  ((vertexGluing c).pos a t).trans (congrArg _ (cable_collar c a t))

/-! ## The node chart -/

def resetAngle (a : Angles) := (cuspPhase c * a.1, a.2)

lemma resetAngle_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      Manifold.Orientation.torusOrientation (resetAngle c) :=
  (Manifold.Orientation.positive_rotation _).leftProd
    (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation)

lemma resetAngle_bij : Bijective (resetAngle c) :=
  bijective_iff_has_inverse.mpr
    ⟨fun a => ((cuspPhase c)⁻¹ * a.1, a.2),
      by intro a; simp [resetAngle], by intro a; simp [resetAngle]⟩

variable {s : ℝ}

open Classical in
def scaleDepth (s : ℝ) : Band :=
  if h : s/9 ∈ Band then ⟨s/9, h⟩ else 0

lemma scaleDepth_val (hs : s ∈ seamInterval) : (scaleDepth s).val = s/9 := by
  have l : s/9 ∈ Band := by
    obtain ⟨a, b⟩ := wide_of hs
    constructor <;> linarith
  rw [scaleDepth, dite_eq_left l]

lemma scaleDepth_zero : scaleDepth 0 = 0 :=
  Subtype.ext ((scaleDepth_val seamInterval_zero).trans (zero_div _))

lemma scaleDepth_pos (hs : s ∈ seamInterval) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
      Manifold.Orientation.bandOrientation scaleDepth s :=
  (Manifold.Orientation.positive_band_val.pointwise _).of_comp_left Subtype.val_injective
    (((Manifold.Orientation.positive_real (f := fun t => t/9) (by fun_prop) (by simp)).pointwise
          s).germ
      (by filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using (scaleDepth_val ht).symm))

def nodeChart (p : (Circle × Circle) × ℝ) :=
  (vertexGluing c).bicollar (resetAngle c p.1, scaleDepth p.2)

lemma nodeChart_pos (a) (hs : s ∈ seamInterval) :
    Manifold.Orientation.PreservesOrientationAt cylinderOrientation (pageInterior c).orientation
      (nodeChart c) (a, s) :=
  (((resetAngle_pos c).pointwise _).prod (scaleDepth_pos hs)).comp ((vertexGluingPos c).pointwise _)

lemma nodeChart_inj (s) : Injective (fun a => nodeChart c (a, s)) :=
  fun _ _ h => (resetAngle_bij c).1 (Prod.mk.inj ((vertexGluing c).bicollarEmb.injective h)).1

lemma nodeChart_nodeTorus (a) : nodeChart c (a, 0) = nodeTorus c (resetAngle c a) := by
  rw [nodeChart, scaleDepth_zero]; rfl

lemma angle_node (a b) :
    cuspAngle c ((vertexGluing c).bicollar (a, b)) = (cuspPhase c)⁻¹ * a.1 := by
  rcases le_total b.val 0 with h|h
  · let t : Half := ⟨-b.val, neg_nonneg.mpr h, by linarith [b.2.1]⟩
    rw [show b = Band.neg t from Subtype.ext (neg_neg _).symm]
    exact angle_product c _ (node_negative c a t)
  · let t : Half := ⟨b.val, h, b.2.2⟩
    exact (angle_cable c _ (node_positive c a t)).trans (by rw [cableAngle_tip])

lemma nodeChart_cuspAngle (a s) : cuspAngle c (nodeChart c (a, s)) = a.1 := by
  rw [nodeChart, angle_node]
  exact inv_mul_cancel_left _ _

end Western.PageCharts.Coordinates

end

end OAI.Geometry.ExoticSphere

/-! ## Orbit atlas on each raw vertex -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Western.PageCharts.Coordinates
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
open Manifold.PlanarIsotopy hiding liftAngle
open Skein.FramedCurve
open PageFibration PageFibration.PuncturedDisk

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing Lattice.AttachingRegions
open Decomposition.Seams hiding fiberAction
open Decomposition.Western
open Decomposition.Western hiding pantsVertex cablePiece

variable (c b : Bool)

def pieceIndex : Seam := if b then cableVertex c else pantsIndex c

abbrev pieceInterior := (vertex (pieceIndex c b)).toCollaredPiece.inside

def pieceInclusion :
    (b : Bool) → Manifold.Collars.BodyEmbedding (vertex (pieceIndex c b)).body (filledPage c).body
  | false => (vertexGluing c).L
  | true => (vertexGluing c).R

def pieceEmbedding : Manifold.Collars.OrientedEmbedding (pieceInterior c b) (pageInterior c) where
  f := (pieceInclusion c b).inside
  inj := (pieceInclusion c b).inj
  preservesOrientation := by cases b; exact vertexGluingPosL c; exact vertexGluingPosR c

def ramified := !c && b

def puncturedDomain := (part c b).truncatedDomain (ramified c b) 0

def angularFactor := if b then cuspPhase c else 1

lemma puncturedDomain_chartDomain : puncturedDomain c b ⊆ Coordinates.chartDomain (part c b) := by
  cases c <;> cases b <;> first | exact Subset.rfl | exact branchDomain_chartDomain

def legLabels : Fin 3 ≃ Option (Fin 2) where
  toFun := if ramified c b then ![some 1, some 0, none] else ![some 0, some 1, none]
  invFun := fun j => j.elim 2 (if ramified c b then ![1, 0] else ![0, 1])
  left_inv := by revert c b; unfold LeftInverse; decide
  right_inv := by revert c b; unfold RightInverse LeftInverse; decide

def outerLeg (i : Bool) := (Coordinates.legLabels c b).symm (some (PuncturedDisk.label i))

lemma outerLeg_cone : ∀ c, outerLeg c true false = filledLeg c := by decide

lemma legLabels_two : ∀ c b, Coordinates.legLabels c b 2 = none := by decide

def pantsChart : (part c b).DiskChart (ramified c b) 0 (angularFactor c b) :=
  Classical.choice (has_diskChart _ (outwardDepth_zero_mem _) _)

def pantsEmbedding :
    Manifold.Collars.OrientedEmbedding (page 2) (PantsCharts.pantsInterior
        (pants (pieceIndex c b))) :=
  (PantsCharts.punctureCharts_pos (by decide) _ (smooth_pants _) (Coordinates.legLabels c b)).choose

lemma pantsEmbedding_onto : Surjective (pantsEmbedding c b).f :=
  (PantsCharts.punctureCharts_pos (by decide) _ (smooth_pants _)
      (Coordinates.legLabels c b)).choose_spec.1

lemma pantsEmbedding_cuff (j) (y : Circle) (d : OpenUnit) :
    (pantsEmbedding c b).f (cuff (Coordinates.legLabels c b j) (y, d.val)) =
      (pants (pieceIndex c b)).collaredSurface.innerCollar ((j, y), d) :=
  (PantsCharts.punctureCharts_pos (by decide) _ (smooth_pants _)
      (Coordinates.legLabels c b)).choose_spec.2 ..

/-- Orbit disk chart of the raw reach. -/
def unfilledChart (p : Circle × ℂ) : (pieceInterior c b).X :=
  (unfilledPart (pieceIndex c b)).inside
    (cuspPhase c * p.1, (pantsEmbedding c b).f ((pantsChart c b).toPage p.2))

lemma unfilledChart_pos (p : Circle × ℂ) (h : p.2 ∈ puncturedDomain c b) :
    Manifold.Orientation.PreservesOrientationAt orbit (pieceInterior c b).orientation
      (unfilledChart c b) p := by
  have k := positive_unfilledPart (pieceIndex c b)
  rw [bundleOrientation, Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _
      (by decide)] at k
  exact (((Manifold.Orientation.positive_rotation (cuspPhase c)).pointwise p.1).prod
    (((pantsChart c b).mount_pos h).comp ((pantsEmbedding c b).preservesOrientation.pointwise _))).comp (k.pointwise _)

lemma unfilledChart_inj : InjOn (unfilledChart c b) (Prod.snd ⁻¹' puncturedDomain c b) := by
  rintro ⟨x, z⟩ h ⟨y, w⟩ k e
  obtain ⟨a, f⟩ := Prod.mk.inj ((unfilledPart (pieceIndex c b)).inj e)
  exact Prod.ext (mul_left_cancel a) ((pantsChart c b).inj h k ((pantsEmbedding c b).inj f))

lemma unfilledChart_to (p) : unfilledChart c b p ∈ range (unfilledPart (pieceIndex c b)).inside :=
  ⟨_, rfl⟩

lemma unfilledChart_onto (u) (h : u ∈ range (unfilledPart (pieceIndex c b)).inside) :
    ∃ p, p.2 ∈ puncturedDomain c b ∧ unfilledChart c b p = u := by
  obtain ⟨⟨x, y⟩, rfl⟩ := h
  change Circle at x
  obtain ⟨g, rfl⟩ := pantsEmbedding_onto c b y
  obtain ⟨z, hz, rfl⟩ := (pantsChart c b).onto g
  exact ⟨((cuspPhase c)⁻¹ * x, z), hz, by rw [unfilledChart, mul_inv_cancel_left]⟩

def legCollar (j : Fin 3) (a : Angles) (d : OpenUnit) : (pieceInterior c b).X :=
  (unfilledPart (pieceIndex c b)).inside
    ((baseBody _).innerCollar ((CircleProduct.parametrization 3).chart j a, d))

lemma legCollar_eq_unfilledCollar (j a d) :
    (vertex (pieceIndex c b)).body.inner.f (legCollar c b j a d) =
    (unfilledPart (pieceIndex c b)).point (CircleProduct.collar _ j a (toHalf d)) :=
  ((unfilledPart (pieceIndex c b)).formula _).trans
    (congrArg _ ((baseBody _).map_innerCollar _))

lemma unfilledChart_cuff {z : ℂ} (x : Circle) (j) (y : Circle) (d : OpenUnit)
    (e : (pantsChart c b).toPage z = cuff (Coordinates.legLabels c b j) (y, d.val)) :
    unfilledChart c b (x, z) = legCollar c b j (cuspPhase c * x, y) d := by
  rw [unfilledChart, e, pantsEmbedding_cuff, legCollar]
  congr 1
  exact congrFun (Manifold.Orientation.Products.productBody_rise (A := smoothCircle)
    (Manifold.Orientation.Surface.puncturedSphereBody (pants (pieceIndex c b)))).symm (((cuspPhase c * x), (j, y)), d)

lemma unfilledChart_inner (i) (x y : Circle) (d : OpenUnit) (hd : d.val ≤ 1/2) :
    unfilledChart c b (x, (part c b).innerChart (ramified c b) i y d.val) =
    legCollar c b (outerLeg c b i) (cuspPhase c * x, y) d := by
  apply unfilledChart_cuff
  rw [outerLeg, Equiv.apply_symm_apply]
  exact (pantsChart c b).cuff_inner i y ⟨d.2.1, hd⟩

def nodeAngles (a : Angles) :=
  if b then cableCoords c (resetAngle c a) else resetAngle c a

lemma nodeAngles_eq (a : Angles) :
    (cuspPhase c * ((part c b).angleMap a).1,
      angularFactor c b * ((part c b).angleMap a).2⁻¹) = nodeAngles c b a := by
  obtain ⟨x, y⟩ := a
  cases c <;> cases b <;>
    simp [part, rightModel, angleMap, resetAngle, nodeAngles, cuspPhase, angularFactor, cableCoords,
        div_eq_mul_inv]

variable {s : ℝ}

def depth (hs : s ∈ seamInterval) (l : (part c b).orientHeight s < 0) : OpenUnit :=
  ⟨(part c b).distance 0 s, ((part c b).outer_band (outwardDepth_zero_mem _) (inward hs l)).2⟩

lemma unfilledChart_outer (a) (hs : s ∈ seamInterval) (l : (part c b).orientHeight s < 0) :
    unfilledChart c b ((part c b).outerChart (a, s)) =
    legCollar c b 2 (nodeAngles c b a) (Coordinates.depth c b hs l) := by
  rw [← nodeAngles_eq]
  apply unfilledChart_cuff
  rw [legLabels_two]
  exact (pantsChart c b).cuff_outerProfile _ (inward hs l)

lemma nodeCoord_mem_puncturedDomain (a) (hs : s ∈ seamInterval) (l : (part c b).orientHeight s <
      0) :
    ((part c b).outerChart (a, s)).2 ∈ puncturedDomain c b :=
  (part c b).outer_mem_truncatedDomain _ _ (outwardDepth_zero_mem _) (inward hs l)

def unfilledChartInPage := (pieceEmbedding c b).f ∘ unfilledChart c b

lemma unfilledChartInPage_meet (a) (hs : s ∈ seamInterval) (l : (part c b).orientHeight s < 0) :
    unfilledChartInPage c b ((part c b).outerChart (a, s)) = nodeChart c (a, s) := by
  rw [unfilledChartInPage, comp_apply, unfilledChart_outer _ _ _ hs l]
  apply (filledPage c).body.inner.open_emb.injective
  change (filledPage c).body.inner.f ((pieceInclusion c b).inside _) = _
  rw [(pieceInclusion c b).formula, legCollar_eq_unfilledCollar, nodeChart]
  cases b
  · have e : scaleDepth s = Band.neg (toHalf (Coordinates.depth c false hs l)) := by
      apply Subtype.ext
      rw [scaleDepth_val hs]
      change s/9 = -((0-s)/9)
      ring
    rw [e]
    exact (node_negative ..).symm
  · have e : scaleDepth s = Band.pos (toHalf (Coordinates.depth c true hs l)) := by
      apply Subtype.ext
      rw [scaleDepth_val hs]
      change s/9 = (part c true).distance 0 s
      simp [distance, orientHeight, part_side]
    rw [e]
    exact (node_positive ..).symm

lemma unfilledChartInPage_mem (p) : unfilledChartInPage c b p ∈ unfilledRegion c := by
  cases b
  · exact productInclusion_mem _ _
  exact cableInclusion_mem _ _

lemma unfilledChartInPage_cuspAngle (k : part c b ≠ rightCable) (x z) :
    cuspAngle c (unfilledChartInPage c b (x, z)) = x := by
  cases b
  · exact (cuspAngle_productInclusion c _).trans (inv_mul_cancel_left _ x)
  cases c; exact (k rfl).elim
  exact (cuspAngle_cableInclusion true _).trans (inv_mul_cancel_left _ x)

lemma unfilledChartInPage_B (x z) : cuspAngle false (unfilledChartInPage false true (x, z)) =
    cableAngle false ((baseBody _).inner.f
      (x,(pantsEmbedding false true).f ((pantsChart false true).toPage z))) := by
  refine (cuspAngle_cableInclusion false _).trans ?_
  simp [cuspPhase]

lemma unfilledChartInPage_turn (x z) : cuspAngle false (unfilledChartInPage false true (x, z)) =
    x^2 * cuspAngle false (unfilledChartInPage false true (1, z)) := by
  rw [unfilledChartInPage_B, unfilledChartInPage_B]
  exact cableAngle_turn x _

lemma legCollar_cuspAngle (a d) :
    cuspAngle false ((pieceEmbedding false true).f (legCollar false true 0 a d)) = a.1^2 := by
  have e := ((pieceInclusion false true).formula _).trans
    (congrArg _ (legCollar_eq_unfilledCollar false true 0 a d))
  refine (angle_cable false _ e).trans ?_
  erw [cableAngle_zero]
  simp [cuspPhase]

lemma unfilledChartInPage_one (y) (d : OpenUnit) (h : d.val ≤ 1/2) :
    cuspAngle false (unfilledChartInPage false true (1, rightCable.innerChart true true y d.val)) =
      1 := by
  erw [unfilledChartInPage, comp_apply, unfilledChart_inner false true true _ y d h]
  exact (legCollar_cuspAngle _ _).trans (by simp [cuspPhase])

lemma unfilledChartInPage_near : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ rightCable.disk →
    z ∈ branchDomain ∧ cuspAngle false (unfilledChartInPage false true (1, z)) = 1 := by
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1/64)] with z h hz
  rw [Metric.mem_ball, dist_eq_norm] at h
  have l := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2.2)
  let d : OpenUnit := ⟨32*‖z-1‖, by constructor <;> linarith⟩
  have hd : d.val ≤ 1/2 := by dsimp [d]; linarith
  have e : rightCable.innerChart true true (unitDirection (z-1)) d.val = z := by
    change 1 + polarPoint (unitDirection (z-1)) (32*‖z-1‖/32) = z
    rw [mul_div_cancel_left₀ _ (by norm_num), polarPoint_unitDirection, add_sub_cancel]
  rw [← e]
  exact ⟨rightCable.innerChart_mem _ _ _ ⟨d.2.1, hd⟩ (wide_of seamInterval_zero),
      unfilledChartInPage_one _ d hd⟩

lemma tube_legCollar (x y : Circle) (d : OpenUnit) (z : VertexCharge.orientedOpenDisk.X)
    (hz : z.val = polarPoint x⁻¹ (FillingChart.radius d.val)) :
    legCollar c true (filledLeg c) (x, y) d =
      (FillingChart.chart c).f (x^2/y, z) := by
  have e : x^2/y * x⁻¹^2 = y⁻¹ := by rw [inv_pow,div_eq_inv_mul,mul_inv_cancel_right]
  rw [FillingChart.chart_neck c _ x⁻¹ d z hz, e, inv_inv, inv_inv, ← raw_fill]
  rfl

lemma tube_unfilledChart (x y : Circle) (d : OpenUnit) (hd : d.val ≤ 1/2)
    (z : VertexCharge.orientedOpenDisk.X)
    (hz : z.val = polarPoint (cuspPhase c * x)⁻¹ (FillingChart.radius d.val)) :
    unfilledChart c true (x, (part c true).innerChart (ramified c true) false y d.val) =
      (FillingChart.chart c).f ((cuspPhase c * x)^2/y, z) := by
  rw [unfilledChart_inner _ _ _ _ _ _ hd, outerLeg_cone]
  exact tube_legCollar c _ y d z hz

end Western.PageCharts.Coordinates

end

end OAI.Geometry.ExoticSphere

import OAI.Geometry.ExoticSphere.Western.IntersectionBound
import OAI.Geometry.ExoticSphere.Western.PeripheralIsotopies
import OAI.Geometry.ExoticSphere.Western.PeripheralRepresentatives
import OAI.Geometry.ExoticSphere.Western.Tube

/-!
Cuff coordinates give a nonnegative bound for curves missing the node by controlling the parity of
the exceptional slopes.
-/

/-! Reverse longitude in the cable tube. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.DisjointCurves
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface (smoothCircle)
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily Skein.TorusSlopes Skein.SolidTorus Skein.FramedCurve

def mirror :
    Manifold.Collars.OrientedEmbedding VertexCharge.diskBundle VertexCharge.diskBundle.neg where
  f := Prod.map Inv.inv id
  inj := inv_injective.prodMap injective_id
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation _ (Manifold.Orientation.rightFirst _ _).neg _
    rw [← Manifold.Orientation.rightFirst_neg_left]
    exact Manifold.Orientation.negative_reflect_circ.prod
      (Manifold.Orientation.PreservesOrientation.identity _)

lemma derivative_mirror (p) (v : ℂ) :
    derivAt VertexCharge.diskBundle.toOpenManifold VertexCharge.diskBundle.neg.toOpenManifold
      mirror.f p (0, v) = (0, v) := by
  obtain ⟨x, y⟩ := p
  have s :
      SmoothAt (smoothCircle.prod VertexCharge.orientedOpenDisk.toOpenManifold)
        VertexCharge.diskBundle.neg.toOpenManifold mirror.f (x, y) :=
    (placeHere mirror _).smoothAt
  rw [← s.d_slice]
  change derivAt _ (smoothCircle.prod VertexCharge.orientedOpenDisk.toOpenManifold)
    (fun y => ((x : Circle)⁻¹, id y)) y v = _
  rw [(smoothAt_const (B := smoothCircle) _).d_pair smoothAt_id, d_const, d_id]; rfl

lemma mirror_axis : axis.place mirror = axis := by
  have h : axis.s = {p | p.2 = VertexCharge.diskCenter} := axisAt_s
  refine Ribbon.ext ?_ ?_
  · rw [Ribbon.place_s, h]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, h, rfl⟩; exact h
    · rintro ⟨x, y⟩ h
      exact ⟨((x : Circle)⁻¹, y), h, Prod.ext (inv_inv _) rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    have m : mirror.f p ∈ axis.s :=
      h.symm.subset (show p.2 = VertexCharge.diskCenter from h.subset hp)
    rw [Ribbon.place_v _ hp, axis, axisAt_v hp, derivative_mirror, axisAt_v m]

private def reverseSlope (p : FramedSlope) : FramedSlope :=
  { p with slope := (-2, 1), primitive := by rfl, base := (p.base.1⁻¹, p.base.2) }

private def reverseStack (s : OrderedSlopes) : OrderedSlopes :=
  ⟨s.framedSlopes.map reverseSlope, List.pairwise_map.mpr s.heights_increasing⟩

private lemma mirror_layers (s : OrderedSlopes) (h : ∀ p ∈ s.framedSlopes, p.slope = (2, 1)) :
    (layers s).place mirror = layers (reverseStack s) := by
  have mem p (hp : p ∈ s.framedSlopes) : reverseSlope p ∈ (reverseStack s).framedSlopes :=
    List.mem_map.mpr ⟨_, hp, rfl⟩
  have e p (hp : p ∈ s.framedSlopes) z :
      (reverseSlope p).point z =
      (((p.point z).1.1⁻¹, (p.point z).1.2), (p.point z).2) := by
    simp [FramedSlope.point, reverseSlope, h p hp, slopeMap, mul_comm]
  have map p (hp : p ∈ s.framedSlopes) z :
      mirror.f (radial.f (p.point z)) = radial.f ((reverseSlope p).point z) := by
    rw [e p hp]; rfl
  refine Ribbon.ext ?_ ?_
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, hp, z, rfl⟩ := (mem_layers s).mp hx
      exact (mem_layers _).mpr ⟨_, mem p hp, z, (map p hp z).symm⟩
    · intro x hx
      obtain ⟨_, hq, z, rfl⟩ := (mem_layers _).mp hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ⟨_, (mem_layers _).mpr ⟨p, hp, z, rfl⟩, map p hp z⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, z, rfl⟩ := (mem_layers s).mp hx
    rw [Ribbon.place_v _ hx, layers_v hp, derivative_mirror, map p hp, layers_v (mem p hp), e p hp]
    rfl

lemma mirror_stackUnion {s : OrderedSlopes} (h : ∀ p ∈ s.framedSlopes, p.slope = (2, 1)) (f) :
    ∃ t, (coreWithLayers f s).place mirror = coreWithLayers f t ∧ VertexCharge.hasCableSlope t := by
  refine ⟨reverseStack s, ?_, ?_⟩
  · cases f
    · exact mirror_layers s h
    refine Ribbon.graph_inj ?_
    rw [coreWithLayers_true, coreWithLayers_true, Ribbon.place_union, Ribbon.graph_union,
      Ribbon.graph_union, mirror_layers s h, mirror_axis]
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact Or.inr rfl

section
variable {Y : Manifold.Collars.OrientedManifold 3} {b : Bool}
variable (T : VertexCharge.VertexModel Y.neg b)

/-- Reversed cable tube. -/
def tubeEmbedding (h : b = true) : Manifold.Collars.OrientedEmbedding VertexCharge.diskBundle Y :=
  mirror.comp ⟨(T.tube h).f, (T.tube h).preservesOrientation.negL, (T.tube h).inj⟩

lemma tubeEmbedding_eq (h : b = true) (a : FramedLink) :
    a.place (tubeEmbedding (Y := Y) T h) = Ribbon.place (M := VertexCharge.diskBundle) (N := Y.neg)
      (a.place (N := VertexCharge.diskBundle.neg) mirror) (T.tube h) :=
  Ribbon.place_then _ _ _

def peripheralLink (g : VertexCharge.Free b → OrderedSlopes) : Ribbon Y.toOpenManifold :=
  T.peripheralRibbon (fun i => (g i).link)

lemma peripheralLink_supported (g : VertexCharge.Free b → OrderedSlopes) :
    T.NormalForm false (peripheralLink (Y := Y) T g) :=
  ⟨_, T.centralRibbons_empty, g, Ribbon.union_empty_left.symm⟩

lemma peripheralLink_free (h : b = true) (g : VertexCharge.Free b → OrderedSlopes) :
    Disjoint (peripheralLink (Y := Y) T g).s (range (tubeEmbedding (Y := Y) T h).f) := by
  refine disjoint_left.mpr ?_
  rintro x hx ⟨y, rfl⟩
  obtain ⟨i, q, -, e⟩ := (T.mem_peripheralRibbon _).mp hx
  exact disjoint_left.mp (T.collarPlacement_tube i h) ⟨q, e⟩ ⟨_, rfl⟩

lemma peripheralLink_join (h : b = true) (g : VertexCharge.Free b → OrderedSlopes)
    (s : OrderedSlopes) (u : ∀ p ∈ s.framedSlopes, p.slope = (2, 1)) (f) :
    ∃ x : Ribbon Y.toOpenManifold, T.NormalForm f x ∧
      x.penGraph = (peripheralLink (Y := Y) T g).penGraph ∪
        ((coreWithLayers f s).place (tubeEmbedding (Y := Y) T h)).penGraph := by
  obtain ⟨t, e, k⟩ := mirror_stackUnion u f
  rw [tubeEmbedding_eq, e]
  exact ⟨_, (T.centralRibbons_wreath (h := h) k).assemble g,
    (T.assemble_graph _).trans (union_comm ..)⟩

end

open Decomposition.Western PageCharts
variable (T : VertexModels) (c : Bool)

abbrev CuffStacks (i : Incidence.Seam) := VertexCharge.Free (VertexCharge.cable i) → OrderedSlopes

abbrev leftInterior (c) := (pantsVertex c).toCollaredPiece.inside

abbrev rightInterior (c) := (cablePiece c).toCollaredPiece.inside

abbrev exceptionalTubeEmbedding :=
  tubeEmbedding (Y := rightInterior c) (T (Seams.cableVertex c)).toVertexModel
  (by cases c <;> rfl)

def pointMap {M N : Manifold.Collars.OrientedManifold 3}
    (f : Manifold.Collars.OrientedEmbedding M N) (z : M.X × ModelSpace M.toOpenManifold) :=
  (f.f z.1, derivAt M.toOpenManifold N.toOpenManifold f.f z.1 z.2)

lemma graph_place {M N : Manifold.Collars.OrientedManifold 3}
    (f : Manifold.Collars.OrientedEmbedding M N) (a : Ribbon M.toOpenManifold) :
    (a.place f).penGraph = pointMap f '' a.penGraph := Ribbon.graph_map

abbrev leftPeripheralLink := peripheralLink (Y := leftInterior c) (T (pantsIndex c)).toVertexModel

abbrev rightPeripheralLink :=
  peripheralLink (Y := rightInterior c) (T (Seams.cableVertex c)).toVertexModel

variable (g : CuffStacks (pantsIndex c)) (h : CuffStacks (Seams.cableVertex c))

def peripheralPlacement : EmbeddedSolidTorus (filledPage c).toCollaredPiece.inside where
  framedLink := joinLinks c (leftPeripheralLink T c g) (rightPeripheralLink T c h)
  embedding := (exceptionalTubeEmbedding T c).comp (cableEmbedding c)
  free := by
    apply disjoint_left.mpr
    rintro _ a ⟨x, rfl⟩
    rcases a with ⟨y,_,e⟩|⟨y,hy,e⟩
    · exact disjoint_left.mp (disjoint_pieces c) ⟨y, e⟩ ⟨_, rfl⟩
    · have eq : y = (exceptionalTubeEmbedding T c).f x := (cableEmbedding c).inj e
      subst y
      exact disjoint_left.mp (peripheralLink_free (Y := rightInterior c) _ _ h) hy ⟨x, rfl⟩

lemma peripheralPlacement_graph (a : FramedLink) :
    ((peripheralPlacement T c g h).act a).penGraph =
      ((leftPeripheralLink T c g).place (productEmbedding c)).penGraph ∪
      (((rightPeripheralLink T c h).place (cableEmbedding c)).penGraph ∪

       ((a.place (exceptionalTubeEmbedding T c)).place (cableEmbedding c)).penGraph) := by
  rw [EmbeddedSolidTorus.act, Ribbon.graph_union]
  dsimp only [peripheralPlacement]
  rw [joinLinks, Ribbon.graph_union, union_assoc, Ribbon.place_then]

lemma placement_on_stacks (s : OrderedSlopes) (u : ∀ p ∈ s.framedSlopes, p.slope = (2, 1)) (f) :
    IsSplitLink T c f ((peripheralPlacement T c g h).act (coreWithLayers f s)) := by
  obtain ⟨y, w, e⟩ :=
    peripheralLink_join (Y := rightInterior c) (T (Seams.cableVertex c)).toVertexModel
    (by cases c <;> rfl) h s u f
  refine ⟨_, y, peripheralLink_supported (Y := leftInterior c) _ g, w, Ribbon.graph_inj ?_⟩
  rw [peripheralPlacement_graph, joinLinks, Ribbon.graph_union, graph_place (cableEmbedding c) y, e,
      image_union,
    ← graph_place, ← graph_place]

end Western.DisjointCurves

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.DisjointCurves
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Skein.FramedCurve
open Manifold.PlanarIsotopy hiding spin_zero spin_add

open PageFibration PageFibration.PuncturedDisk
open Skein.TorusSlopes hiding thickenedTorus

open PageCharts PageCharts.Coordinates
open Decomposition.Seams (vertexModel legLabels)

open Decomposition.Western hiding pantsVertex cablePiece

namespace CuffCoordinates

variable (c b : Bool)

lemma mem_halfInterval (d : RadiusInterval) : d.val ∈ Ioc (0 : ℝ) (1/2) :=
  ⟨(by norm_num : (0 : ℝ) < 1/4).trans d.2.1, d.2.2.le.trans (by norm_num)⟩

def depth (d : RadiusInterval) : OpenUnit :=
  ⟨d.val, (mem_halfInterval d).1, (mem_halfInterval d).2.trans_lt (by norm_num)⟩

def cut (r : PuncturedDisk) (d : RadiusInterval) := r.orientHeight (-9*d.val)

lemma narrow (r : PuncturedDisk) (d : RadiusInterval) : cut r d ∈ seamInterval := by
  apply seamInterval_of
  obtain ⟨l, h⟩ := d.property
  unfold cut orientHeight; split <;> constructor <;> linarith

lemma cut_out (r : PuncturedDisk) (d : RadiusInterval) : r.orientHeight (cut r d) < -1 := by
  rw [cut, out_out]
  linarith [d.2.1]

def scale : BoundaryLabel → RadiusInterval → ℝ
  | none,d => (part c b).radiusAtHeight (cut (part c b) d)
  | some i,d => innerChartRadius (ramified c b) i d.val

lemma size (l : BoundaryLabel) (d : RadiusInterval) :
    scale c b l d ∈ (part c b).size l := by
  rcases l with _|i
  · exact seamChart_size _ (narrow _ d)
  have h := innerChartRadius_small (ramified c b) i (mem_halfInterval d)
  exact ⟨h.1, h.2.trans_lt (by norm_num)⟩

lemma scale_strict (i) : StrictMono (scale c b (some i)) := by
  intro x y e
  have h := (mem_halfInterval x).1
  rw [scale, scale]; unfold innerChartRadius; split <;> gcongr

lemma scale_inj (l) : Injective (scale c b l) := by
  rcases l with _|i
  · intro x y e; rw [scale, scale] at e
    have h := congrArg (part c b).altitude e
    rw [altitude_rad _ (wide_of (narrow _ _)),
      altitude_rad _ (wide_of (narrow _ _))] at h
    exact Subtype.ext (by linarith [(part c b).out_injective h])
  exact (scale_strict c b i).injective

lemma near (l : BoundaryLabel) (d : RadiusInterval) (σ) (h : σ ∈ Icc (-1 : ℝ) 1) :
    (part c b).levelCircle l (scale c b l d) ⊆ (part c b).truncatedDisk σ := by
  have w := wide_of (seamInterval_of
    (Icc_subset_Icc (by norm_num) (by norm_num) h))
  intro z hz
  refine ⟨(levelCircle_enclosesBoundary (CuffCoordinates.size c b l d)).sub hz,
      mem_ball_zero_iff.mpr ?_⟩
  rcases l with _|i
  · rw [lt_rad _ w (norm_nonneg _), mem_sphere_zero_iff_norm.mp hz,
      scale, altitude_rad _ (wide_of (narrow _ _))]
    refine (cut_out _ _).trans_le ?_
    unfold orientHeight; split; linarith [h.2]; exact h.1
  linarith [(levelCircle_bound (CuffCoordinates.size c b _ d) hz).1, (part c b).rad_hi w]

def cuffIndex : BoundaryLabel → Fin 3
  | none => 2
  | some i => outerLeg c b i

def dir : BoundaryLabel → Circle → Circle
  | none,y => angularFactor c b * y⁻¹
  | some _,y => y

lemma coordinates_in_collar (l) (d : RadiusInterval) (x y : Circle) :
    ((pairedCharts c).torusChart b).raw (x, circle (part c b) l (scale c b l d) y) =
      (pieceEmbedding c b).f (legCollar c b (cuffIndex c b l) (cuspPhase c * x, dir c b l y)
          (CuffCoordinates.depth d)) := by
  rcases l with _|i
  · obtain ⟨a, e⟩ := (part c b).angleMap_bij.2 (x, y)
    have h := narrow (part c b) d
    have j := (cut_out (part c b) d).trans (by norm_num : (-1 : ℝ) < 0)
    have point : (part c b).outerChart (a, cut (part c b) d) =
        (x, circle (part c b) none (scale c b none d) y) := by
      rw [outerChart, circle, PuncturedDisk.center, zero_add]
      dsimp; rw [e]; rfl
    have dep : Coordinates.depth c b h j = CuffCoordinates.depth d := by
      apply Subtype.ext
      change PuncturedDisk.distance _ 0 _ = d.val
      rw [PuncturedDisk.distance, cut, out_out]
      unfold orientHeight; split <;> ring
    rw [← point, orbitMap_on_puncturedDomain c b (Coordinates.nodeCoord_mem_puncturedDomain _ _ _ h
          j), unfilledChartInPage, comp_apply,
      unfilledChart_outer _ _ _ h j, dep, ← nodeAngles_eq, e]
    rfl
  · rw [orbitMap_on_puncturedDomain, unfilledChartInPage, comp_apply]
    · exact congrArg _ (unfilledChart_inner c b i x y (CuffCoordinates.depth d)
          (mem_halfInterval d).2)
    · exact innerChart_mem _ _ _ _ (mem_halfInterval d) (wide_of seamInterval_zero)

abbrev FreeLeg := VertexCharge.Free (VertexCharge.cable (pieceIndex c b))

def label (l) := Seams.legLabels (pieceIndex c b) (cuffIndex c b l)

lemma freeLeg_bijective : ∀ c b, Bijective (CuffCoordinates.label c b) := by
  unfold Bijective Injective Surjective; decide

def cuff (i : FreeLeg c b) : BoundaryLabel :=
  (Equiv.ofBijective _ (freeLeg_bijective c b)).symm i

lemma label_cuff (i : FreeLeg c b) :
    CuffCoordinates.label c b (CuffCoordinates.cuff c b i) = i.val :=
  (Equiv.ofBijective _ (freeLeg_bijective c b)).apply_symm_apply _

abbrev OpenLeg (b : Bool) (l : BoundaryLabel) : Prop := ¬ (b = true ∧ l = some false)

lemma free_of_openLeg :
    ∀ c b l, (CuffCoordinates.label c b l = none → VertexCharge.cable (pieceIndex c b) = false) ↔
    OpenLeg b l := by unfold OpenLeg; decide

def toFreeLeg (l) (u : OpenLeg b l) : FreeLeg c b :=
  ⟨_, (free_of_openLeg c b l).mpr u⟩

lemma free_cuff (i : FreeLeg c b) : OpenLeg b (CuffCoordinates.cuff c b i) := by
  rw [← free_of_openLeg c, label_cuff]; exact i.property

lemma cuff_toFreeLeg (l u) : CuffCoordinates.cuff c b (toFreeLeg c b l u) = l :=
  (freeLeg_bijective c b).1 (label_cuff _ _ _)

lemma toFreeLeg_cuff (i : FreeLeg c b) (u) :
    toFreeLeg c b (CuffCoordinates.cuff c b i) u = i :=
  Subtype.ext (label_cuff c b i)

def freePlace (i : FreeLeg c b) :=
  ((vertexModel (pieceIndex c b)).toVertexModel.collarPlacement i).comp (pieceEmbedding c b).neg

def freeTorusEmbedding (i : FreeLeg c b) : TorusEmbedding (pageInterior c) :=
  ⟨_, placeHere (freePlace c b i), (freePlace c b i).inj⟩

def freeHeight (d : RadiusInterval) : Band :=
  ⟨1 - 2*d.val, by obtain ⟨a, b⟩ := mem_halfInterval d; constructor <;> linarith⟩

lemma down_freeHeight (d) : VertexCharge.collarDepth (freeHeight d) = CuffCoordinates.depth d := by
  apply Subtype.ext
  dsimp [VertexCharge.collarDepth, freeHeight, CuffCoordinates.depth]; ring

lemma free_leg (l) (d : RadiusInterval) (x y : Circle) (u : OpenLeg b l) :
    ((pairedCharts c).torusChart b).raw (x, circle (part c b) l (scale c b l d) y) =
      (freeTorusEmbedding c b (toFreeLeg c b l u)).map ((cuspPhase c * x, dir c b l y),
          freeHeight d) := by
  rw [coordinates_in_collar]
  change (pieceEmbedding c b).f _ =
    (pieceEmbedding c b).f (((vertexModel (pieceIndex c b)).toVertexModel.collarPlacement (toFreeLeg c b l u)).f _)
  rw [VertexCharge.VertexModel.collarPlacement_apply, down_freeHeight,
    ← Seams.pantsReparam_legIndex (pieceIndex c b) (toFreeLeg c b l u) _
      (d:=(CuffCoordinates.depth d).val) ⟨(mem_halfInterval d).1, (mem_halfInterval d).2.trans (by norm_num)⟩, Seams.vertexModel_unfilledEmbedding]
  rw [show (toFreeLeg c b l u).val = Seams.legLabels (pieceIndex c b) (cuffIndex c b l) from rfl,
    Seams.unfilledEmbedding_pants, inv_inv]
  rfl

def freeSlopeCurve (l : BoundaryLabel) (d : RadiusInterval) (k : ℤ) : FramedSlope where
  slope := (k, if l = none then -1 else 1)
  primitive := by unfold Primitive; split <;> simp
  base := (cuspPhase c, dir c b l 1)
  height := freeHeight d
  normalSpeed := 1
  nonzero := one_ne_zero

def ordinary (l) (u : OpenLeg b l) :
    TorusCoordinates ((pairedCharts c).torusChart b) l where
  torusEmbedding := freeTorusEmbedding c b (toFreeLeg c b l u)
  scale := scale c b l
  size := CuffCoordinates.size c b l
  near := near c b l
  scale_inj := scale_inj c b l
  height := freeHeight
  distinct := by
    intro x y e
    have h := congrArg Subtype.val e
    dsimp [freeHeight] at h; exact Subtype.ext (by linarith)
  slopeCurve := freeSlopeCurve c b l
  level _ _ := rfl
  layer _ _ _ := ⟨_, free_leg _ _ _ _ _ _ _⟩
  map_strand d k y := by
    rw [strand, free_leg _ _ _ _ _ _ u]
    congr 1
    cases l <;> simp [FramedSlope.point, dir, freeSlopeCurve, slopeMap, Prod.mk_mul_mk]

def tubePlace :=
  (Skein.SolidTorus.radial.comp (exceptionalTubeEmbedding vertexModel c)).comp (cableEmbedding c)

def tubeTorusEmbedding : TorusEmbedding (pageInterior c) :=
  ⟨_, placeHere (tubePlace c), (tubePlace c).inj⟩

def tubeHeight (d : RadiusInterval) : Band :=
  ⟨2*Decomposition.Seams.FillingChart.radius d.val-1, by
    have := Decomposition.Seams.FillingChart.radius_lt (CuffCoordinates.depth d).property.2
    change Decomposition.Seams.FillingChart.radius d.val < _ at this
    constructor
    · linarith [Decomposition.Seams.FillingChart.radius_pos d.val]
    · linarith⟩

lemma tubeHeight_mono : StrictMono tubeHeight := by
  intro _ _ h
  unfold tubeHeight; rw [← Subtype.coe_lt_coe]
  dsimp; linarith [Decomposition.Seams.FillingChart.radius_mono (Subtype.coe_lt_coe.mpr h)]

lemma tube_leg (d : RadiusInterval) (x y : Circle) :
    ((pairedCharts c).torusChart true).raw (x, circle (part c true) (some false)
      (scale c true (some false) d) y) =
      (tubeTorusEmbedding c).map ((y / (cuspPhase c*x)^2, (cuspPhase c*x)⁻¹), tubeHeight d) := by
  rw [coordinates_in_collar, cuffIndex, outerLeg_cone, dir]
  change _ = (pieceEmbedding c true).f
    (((vertexModel (Decomposition.Seams.cableVertex c)).tube (Decomposition.Seams.isCableVertex c)).f
      ((y/(cuspPhase c*x)^2)⁻¹, Skein.SolidTorus.polar ((cuspPhase c*x)⁻¹, tubeHeight d)))
  rw [Decomposition.Seams.vertexModel_tube, inv_div]
  refine congrArg _ (tube_legCollar _ _ _ _ _ ?_)
  rw [Skein.SolidTorus.polar_val,
    show Skein.SolidTorus.level (tubeHeight d) = Decomposition.Seams.FillingChart.radius
      (CuffCoordinates.depth d).val by
      unfold Skein.SolidTorus.level; dsimp [tubeHeight, CuffCoordinates.depth]; ring]
  rfl

def tubeSlopeCurve (d : RadiusInterval) (k : ℤ) : FramedSlope where
  slope := (1-2*k, -k)
  primitive := by simp [Primitive, mul_comm 2 k]
  base := ((cuspPhase c ^ 2)⁻¹, (cuspPhase c)⁻¹)
  height := tubeHeight d
  normalSpeed := 1
  nonzero := one_ne_zero

def exceptional : TorusCoordinates ((pairedCharts c).torusChart true) (some false) where
  torusEmbedding := tubeTorusEmbedding c
  scale := scale c true (some false)
  size := CuffCoordinates.size c true _
  near := near c true _
  scale_inj := scale_inj c true _
  height := tubeHeight
  distinct := tubeHeight_mono.injective
  slopeCurve := tubeSlopeCurve c
  level _ _ := rfl
  layer _ _ _ := ⟨_, tube_leg _ _ _ _⟩
  map_strand d k y := by
    rw [strand, tube_leg]
    congr 1
    simp [FramedSlope.point, tubeSlopeCurve, slopeMap, Prod.mk_mul_mk, mul_pow, zpow_sub, zpow_mul',
      div_eq_mul_inv]
    refine Prod.ext (Prod.ext ?_ (mul_comm ..)) rfl
    exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)

def torusCoords :
    (b : Bool) → (l : BoundaryLabel) → TorusCoordinates ((pairedCharts c).torusChart b) l
  | false,l => ordinary c false l (by simp [OpenLeg])
  | true,none => ordinary c true _ (by simp [OpenLeg])
  | true,some true => ordinary c true _ (by simp [OpenLeg])
  | true,some false => exceptional c

theorem exceptionalSlopes : (torusCoords c true (some false)).ExceptionalSlopes where
  order h := tubeHeight_mono ((scale_strict c true false).lt_iff_lt.mp h)
  slope _ _ := rfl

lemma torusEmbedding (l) (u : OpenLeg b l) :
    (torusCoords c b l).torusEmbedding = freeTorusEmbedding c b (toFreeLeg c b l u) := by
  rcases l with _|(_|_) <;> cases b <;> first | exact (u ⟨rfl,rfl⟩).elim | rfl

def cuffStacks (s : BoundaryLabel → OrderedSlopes) : CuffStacks (pieceIndex c b) :=
  s ∘ CuffCoordinates.cuff c b

def orientedStack (s : BoundaryLabel → OrderedSlopes) (l) :=
  ((torusCoords c b l).torusEmbedding.apply (s l).link).penGraph

lemma cuffStacks_graph (s : BoundaryLabel → OrderedSlopes) :
    ((peripheralLink (Y := pieceInterior c b) (vertexModel (pieceIndex c b)).toVertexModel
          (cuffStacks c b s)).place
      (pieceEmbedding c b)).penGraph =
    ⋃ l, ⋃ (_ : OpenLeg b l), orientedStack c b s l := by
  have e (i : FreeLeg c b) :
      pointMap (pieceEmbedding c b) ''
        (((cuffStacks c b s i).link).place ((vertexModel (pieceIndex c b)).toVertexModel.collarPlacement i)).penGraph =
        orientedStack c b s (CuffCoordinates.cuff c b i) := by
    rw [orientedStack, torusEmbedding _ _ _ (free_cuff c b i), toFreeLeg_cuff]
    change pointMap (pieceEmbedding c b).neg '' _ =
      (((cuffStacks c b s i).link).place (freePlace c b i)).penGraph
    rw [freePlace, Ribbon.place_then, graph_place (pieceEmbedding c b).neg]
  rw [graph_place, peripheralLink, VertexCharge.VertexModel.peripheralRibbon_graph, image_iUnion]
  simp_rw [e]
  refine Subset.antisymm (iUnion_subset fun i => ?_)
    (iUnion_subset fun l => iUnion_subset fun u => ?_)
  · intro _ h
    exact mem_iUnion_of_mem (CuffCoordinates.cuff c b i) (mem_iUnion_of_mem (free_cuff c b i) h)
  · exact fun _ h => mem_iUnion_of_mem (toFreeLeg c b l u) (by rwa [cuff_toFreeLeg])

lemma total_graph (s t : BoundaryLabel → OrderedSlopes) :
    ((peripheralPlacement vertexModel c (cuffStacks c false s) (cuffStacks c true t)).act
      (Skein.SolidTorus.layers (t (some false)))).penGraph =
      (⋃ l, orientedStack c false s l) ∪ (⋃ l, orientedStack c true t l) := by
  rw [peripheralPlacement_graph]
  congr 1
  · refine (cuffStacks_graph c false s).trans ?_
    simp [OpenLeg]
  · have e :
        ((rightPeripheralLink vertexModel c (cuffStacks c true t)).place
            (cableEmbedding c)).penGraph =
        ⋃ l, ⋃ (_ : OpenLeg true l), orientedStack c true t l :=
      cuffStacks_graph c true t
    rw [e, Skein.SolidTorus.layers, ← Ribbon.place_then _ Skein.SolidTorus.radial,
        ← Ribbon.place_then]
    change _ ∪ orientedStack c true t (some false) = _
    refine Subset.antisymm (union_subset (iUnion_subset fun l =>
      iUnion_subset fun _ => subset_iUnion _ _) (subset_iUnion _ _)) (iUnion_subset fun l => ?_)
    by_cases e : l = some false
    · subst l; exact subset_union_right
    exact fun _ h => Or.inl (mem_iUnion_of_mem l
      (mem_iUnion_of_mem (show OpenLeg true l from fun k => e k.2) h))

end CuffCoordinates
end Western.DisjointCurves

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.DisjointCurves
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Skein.FramedCurve
open Manifold.PlanarIsotopy hiding spin_zero spin_add

open PageFibration PageFibration.PuncturedDisk
open Skein.TorusSlopes hiding thickenedTorus

open PageCharts PageCharts.Coordinates
open Decomposition.Seams (vertexModel legLabels)

open Decomposition.Western hiding pantsVertex cablePiece

open Skein.EnhancedSewing _root_.OAI.Geometry.ExoticSphere.Western.Cap Skein.SolidTorus Annulus.MixedDiagrams
open Skein.PhasedTangle hiding Fiber LocalPhases

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {s : Pages.Page H R}
variable (F : Skein.TangleOperad.PerfectAction H R) (g : MixedEvaluation F.action)
  (shows : ExchangeRealizable)

variable (gar : CableGeneration g)
variable (c : Bool)
variable (emb : Manifold.Collars.OrientedEmbedding s.surface.cylinder.inside
    (filledPage c).toCollaredPiece.inside)
variable (num : s.Label → ℕ)
variable (nh : AnnularWords.WritheCorrection.HasPhaseLift (filledPage c).toCollaredPiece)
include gar

private lemma bound_of_oddSlopes (v : CuffStacks (pantsIndex c)) (w : CuffStacks (Decomposition.Seams.cableVertex c))
    (t : OrderedSlopes) (odd : ∀ p ∈ t.framedSlopes, Odd p.slope.1)
    {x y : perfectCategory H R (filledPage c).toCollaredPiece} {d}
    (hy : y ∈ g.val (Skein.TangleOperad.Color.empty .lifted (filledPage c).toCollaredPiece) 0
      ((peripheralPlacement vertexModel c v w).act (layers t)))
    (back : (perfectCategory H R (filledPage c).toCollaredPiece).ShiftedIso y x d)
    (fee : Odd t.framedSlopes.length ∨ (StandardSlopes t ∧ d = 0)) :
    (ofEmbedding vertexModel c emb num nh).GeneratedAbove (bareTheory F g shows) 0 x := by
  have bearing :=
    gar.growth (i := Skein.TangleOperad.Color.empty .lifted (filledPage c).toCollaredPiece)
      (peripheralPlacement vertexModel c v w) (layers t) (g.no_halves nh) y hy
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.GeneratedInDegrees.shift
    (F.action.shift _) bearing ?_ back
  rintro z e ⟨_, ⟨_, ⟨f, u, rfl, kg, par⟩, rfl, cost⟩, hz⟩

  have bays := placement_on_stacks vertexModel c v w u kg f
  rcases fee with k | ⟨pl,rfl⟩
  · cases f
    · exact (Nat.not_even_iff_odd.mpr k
        ((gar.parity t odd).mp (par.mp rfl))).elim
    exact Or.inr ((flagged_iff_split F g shows vertexModel c emb num nh z).mpr ⟨_, bays, hz⟩)
  · exact Or.inl ⟨(admissible_iff_split F g shows vertexModel c emb num nh z).mpr ⟨_, _, bays, hz⟩,
      by rw [zero_add]; exact cost ⟨t,rfl,pl⟩⟩

open CuffCoordinates in
theorem westernPeripheralBound [BoundaryClassification]  :
    PeripheralBound F g shows (ofEmbedding vertexModel c emb num nh) (pairedCharts c) := by
  intro a ha
  obtain ⟨σ, k, V, G, h, i, se, fee⟩ := ha
  obtain ⟨u⟩ := exists_stackIsotopy (torusCoords c false) V k h
  obtain ⟨v⟩ := exists_stackIsotopy (torusCoords c true) G k i
  obtain ⟨src, dst, eq, p, q, m, e⟩ := u.combineSides v
  let bill := v.stack (some false)
  have fin : dst = (peripheralPlacement vertexModel c (cuffStacks c false u.stack)
      (cuffStacks c true v.stack)).act (layers bill) := by
    apply Ribbon.graph_inj
    rw [e, u.result, v.result, total_graph]; rfl
  subst dst
  obtain ⟨odd, plain⟩ := v.slopeParity (exceptionalSlopes c)
  intro x hx
  rcases fee with ⟨cheap,cp,cq⟩ | n
  · have z : a = src := by
      refine Ribbon.ext (se.trans eq.symm) ?_
      rw [se]
      rintro _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
      · rw [cp y hy, p y hy]
      · rw [cq y hy, q y hy]
    rw [z, g.val_move _ _ m] at hx
    exact bound_of_oddSlopes F g shows gar c emb num nh _ _ bill odd hx
      (CategoryTheory.BigradedDG.Morita.BundledCategory.ShiftedIso.refl _ x) (.inr ⟨plain cheap, rfl⟩)
  · obtain ⟨y, hy, d, ⟨cost⟩⟩ := g.val_reframe (se.trans eq.symm) hx
    rw [g.val_move _ _ m] at hy
    exact bound_of_oddSlopes F g shows gar c emb num nh _ _ bill odd hy cost.symm
      (.inl (v.count.symm ▸ n))

end Western.DisjointCurves

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western
namespace DisjointCurves
open PageCharts PageCharts.Coordinates

theorem peripheralBound_of_side (c : Bool) :
    PeripheralBound Annulus.MixedDiagrams.diagramActions Annulus.MixedDiagrams.mixedEvaluation
      Annulus.MixedDiagrams.exchange_realizable (chartOnSide c) (pairedCharts c) := by
  unfold chartOnSide ofPresentation
  exact westernPeripheralBound Annulus.MixedDiagrams.diagramActions
    Annulus.MixedDiagrams.mixedEvaluation Annulus.MixedDiagrams.exchange_realizable
    TubeGeneration.tube_generates c _ _ _

theorem disjointBound_of_side (c : Bool) : (chartOnSide c).VacuumBound Annulus.mixedDiagrams :=
  (peripheralBound_of_side c).zeroIntersectionBound
    (pageChart Decomposition.Western.presentation.orientedTransport c) rfl (fun _ => rfl)

end DisjointCurves

theorem disjoint_curve_bound : ∀ k, (pageCharts k).VacuumBound Annulus.mixedDiagrams
  | .B => DisjointCurves.disjointBound_of_side false
  | .C => DisjointCurves.disjointBound_of_side true

end Western

end

end OAI.Geometry.ExoticSphere

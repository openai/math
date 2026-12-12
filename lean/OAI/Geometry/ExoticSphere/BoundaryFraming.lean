import OAI.Geometry.ExoticSphere.BarPairing
import OAI.Geometry.ExoticSphere.BoundaryFraming.ArcCoordinates
import OAI.Geometry.ExoticSphere.Incidence

/-!
The four boundary cycles have respectively four, two, three and two piece arcs alternating with
connecting bands. Their torus coordinates and orientations give a smooth framing of each boundary
three-torus.
-/

namespace OAI.Geometry.ExoticSphere.BoundaryFraming

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.TorusGluing Manifold.Gluing.PairedCylinder
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing AmbientGluing)

namespace AlternatingStrips
variable (n : ℕ)
open ArcCoordinates

abbrev ThreeTorus := Manifold.TorusModel.Torus × Circle

abbrev threeTorus := smoothTorus.prod smoothCircle

abbrev Endpoint := ArcIndex n ⊕ ArcIndex n

def pieceRoute : ComponentMap (Endpoint n) (Endpoint n ⊕ Endpoint n) :=
  ComponentMap.reindex (inl ∘ Sum.map ArcCoordinates.next id)

def bandRoute : ComponentMap (Endpoint n) (Endpoint n ⊕ Endpoint n) :=
  ComponentMap.reindex (inr ∘ Sum.swap)

def cyclicMatching : Matching (Endpoint n ⊕ Endpoint n) (Endpoint n) Empty := by
  refine ⟨pieceRoute n, bandRoute n, ComponentMap.reindex Empty.elim, ?_⟩; let f := (show Equiv.Perm (Endpoint n) from
    Equiv.sumCongr ArcCoordinates.next (Equiv.refl _))
  have e₁ : Bijective (Sum.map ArcCoordinates.next (id (α := ArcIndex n))) :=
    (show Bijective f from f.bijective)
  have e₂ : Bijective (Sum.swap (α := ArcIndex n) (β := ArcIndex n)) := (Equiv.sumComm ..).bijective
  constructor
  · rintro (x|(x|x)) (y|(y|y)) h
    · exact congrArg inl ((e₁.1) (Sum.inl_injective h))
    · exact False.elim (Sum.inl_ne_inr h)
    · exact y.elim
    · exact False.elim (Sum.inl_ne_inr h.symm)
    · exact congrArg (inr ∘ inl) ((e₂.1) (Sum.inr_injective h))
    · exact y.elim
    all_goals exact x.elim
  rintro (x|x)
  · obtain ⟨x, rfl⟩ := e₁.2 x; exact ⟨inl x, rfl⟩
  obtain ⟨x, rfl⟩ := e₂.2 x; exact ⟨inr (inl x), rfl⟩

abbrev torusCopies := tori (ArcIndex n)

abbrev torusLabels := Parametrization.copies (ArcIndex n)

abbrev endpointLabels := cylinderBoundary (torusLabels n)

def endpointPairing :=
  (cyclicMatching n).gluing (cylinderBoundary (endpointLabels n)) (endpointLabels n)
    Parametrization.empty

lemma realizes_matching :
    (cyclicMatching n).Realizes (cylinderBoundary (endpointLabels n))
      (endpointLabels n) Parametrization.empty (endpointPairing n) :=
  Matching.realizes_gluing ..

abbrev stripManifold := Cylinder.manifold (torusCopies n)

abbrev StripSpace := Cylinder.Space (torusCopies n)

abbrev pairedStrips := (stripManifold n).sum (stripManifold n)

def arcProduct (g : ArcIndex n → ClosedBand → Circle) (x : StripSpace n) : ThreeTorus :=
  (x.1.2, g x.1.1 x.2)

lemma continuous_arcProduct (g : ArcIndex n → ClosedBand → Circle) (h : Continuous (uncurry g)) :
    Continuous (arcProduct n g) :=
  (continuous_snd.comp continuous_fst).prodMk
    (h.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

private lemma continuous_of_discrete_prod (g : ArcIndex n → ClosedBand → Circle)
    (h : ∀ i, Continuous (g i)) :
    Continuous (uncurry g) :=
  continuous_iff_continuousAt.mpr fun x => ContinuousAt.congr_of_eventuallyEq
    ((h x.1).continuousAt.comp continuousAt_snd) (by
    filter_upwards [continuousAt_fst (p := x) (show {x.1} ∈ 𝓝 x.1 from (isOpen_discrete _).mem_nhds rfl)] with v hv; exact congrArg (fun y => g y v.2) (show v.1 = x.1 from hv))

def cycleMap := Sum.elim (arcProduct n pieceArc) (arcProduct n bandArc)

lemma isQuotientMap_cycleMap : IsQuotientMap (cycleMap n) := by
  let _ : Finite (ArcIndex n) := inferInstance
  let _ : DiscreteTopology (ArcIndex n) := inferInstance
  let _ : CompactSpace (torusCopies n).X :=
    inferInstanceAs (CompactSpace (ArcIndex n × Manifold.TorusModel.Torus))
  have k : Continuous (cycleMap n) :=
    (continuous_arcProduct n pieceArc (continuous_of_discrete_prod n pieceArc
          continuous_pieceArc)).sumElim (continuous_arcProduct n bandArc
        (continuous_of_discrete_prod n bandArc continuous_bandArc))
  refine k.isClosedMap.isQuotientMap k ?_
  rintro ⟨a,b⟩; obtain ⟨i,u,h|h⟩ := arcs_cover n b
  exact ⟨inl ((i, a), u), Prod.ext rfl h⟩; exact ⟨inr ((i, a), u), Prod.ext rfl h⟩

abbrev leftEndpoint (i : ArcIndex n) (x : Manifold.TorusModel.Torus) :
    (Cylinder.boundary (torusCopies n)).X := inl (i, x)

abbrev rightEndpoint (i : ArcIndex n) (x : Manifold.TorusModel.Torus) :
    (Cylinder.boundary (torusCopies n)).X := inr (i, x)

variable {n} (i : ArcIndex n) (x : Manifold.TorusModel.Torus)

lemma piece_left :
    (endpointPairing n).left (leftEndpoint n i x) =
      inl (leftEndpoint n (ArcCoordinates.next i) x) :=
  ((realizes_matching n).src.map_chart (inl i) x).trans
    (congrArg (fun x : Manifold.TorusModel.Torus => inl (leftEndpoint n (ArcCoordinates.next i) x))
      (TorusMatrix.one_act _))

lemma piece_right : (endpointPairing n).left (rightEndpoint n i x) = inl (rightEndpoint n i x) :=
  ((realizes_matching n).src.map_chart (inr i) x).trans
    (congrArg (fun x : Manifold.TorusModel.Torus => inl (rightEndpoint n i x))
      (TorusMatrix.one_act _))

lemma band_left : (endpointPairing n).right (leftEndpoint n i x) = inr (rightEndpoint n i x) :=
  ((realizes_matching n).dest.map_chart (inl i) x).trans
    (congrArg (fun x : Manifold.TorusModel.Torus => inr (rightEndpoint n i x))
      (TorusMatrix.one_act _))

lemma band_right : (endpointPairing n).right (rightEndpoint n i x) = inr (leftEndpoint n i x) :=
  ((realizes_matching n).dest.map_chart (inr i) x).trans
    (congrArg (fun x : Manifold.TorusModel.Torus => inr (leftEndpoint n i x))
      (TorusMatrix.one_act _))

private lemma across_seam (x y) (e : arcProduct n pieceArc x = arcProduct n bandArc y) :
    ((endpointPairing n).collars (pairedStrips n)).embeddings.Paired (inl x) (inr y) := by
  obtain ⟨⟨i, u⟩, x⟩ := x; obtain ⟨⟨j, v⟩, y⟩ := y
  obtain ⟨rfl, k⟩ := Prod.mk.inj (show (u, pieceArc i x) = (v, bandArc j y) from e)
  rcases pieceArc_eq_bandArc i j k with ⟨rfl,rfl,rfl⟩|⟨i,rfl,rfl⟩
  exact ⟨rightEndpoint n i u, congrArg (pairedStrips n).collar.boundary (piece_right i u),
      congrArg (pairedStrips n).collar.boundary (band_right i u)⟩

  subst i
  exact ⟨leftEndpoint n j u, congrArg (pairedStrips n).collar.boundary (piece_left j u),
      congrArg (pairedStrips n).collar.boundary (band_left j u)⟩

private lemma arcProduct_injective (g : ArcIndex n → ClosedBand → Circle)
    (h : ∀ i j {x y}, g i x = g j y → (i, x) = (j, y)) :
    Injective (arcProduct n g) := by
  rintro ⟨⟨i, x⟩, a⟩ ⟨⟨j, y⟩, b⟩ e; obtain ⟨rfl, k⟩ := Prod.mk.inj (show (x, g i a) = (y, g j b) from e); rcases Prod.mk.inj (h i j k) with ⟨rfl, rfl⟩; rfl

lemma glued_of_same_image (x y) (e : cycleMap n x = cycleMap n y) :
    ((endpointPairing n).collars (pairedStrips n)).embeddings.Identified x y := by
  apply (DisjointEmbeddings.identified_iff ..).2; rcases x with x|x <;> rcases y with y|y
  exact Or.inl (congrArg inl (arcProduct_injective (n := n) pieceArc
        (fun i j => pieceArc_injective i j) e))
  exact Or.inr (Or.inl (across_seam x y e)); exact Or.inr (Or.inr (across_seam y x e.symm))
  exact Or.inl (congrArg inr (arcProduct_injective bandArc (fun i j => bandArc_injective i j) e))

variable (n) in
def collarMap : (Cylinder.boundary (torusCopies n)).X × Band → ThreeTorus :=
  Sum.elim (fun (x : (ArcIndex n× Manifold.TorusModel.Torus) × Band) => (x.1.2,
        pieceCollar (ArcCoordinates.next x.1.1) x.2.val))
           (fun (x : (ArcIndex n × Manifold.TorusModel.Torus) × Band) => (x.1.2,
                 bandCollar x.1.1 x.2.val)) ∘ Homeomorph.sumProdDistrib

private lemma localDiffeomorph_stripMap (g : ArcIndex n → ClosedBand → Circle)
    (h : ∀ i, bandAtlas.LocalDiffeo circleStructure (g i ∘ ClosedBand.into)) :
    (stripManifold n).inner.domain.atlas.LocalDiffeo threeTorus.atlas (arcProduct n g ∘
        (stripManifold n).inner.f) := DiscreteProduct.prod_local_of_fibers _ _ _
      (fun i => SmoothStructure.LocalDiffeo.prod torusAtlas.id_local (h i))

variable (n)

def cycleGluing :
    SmoothGluing (pairedStrips n) (endpointPairing n) (CollaredManifold.ofBoundaryless
        threeTorus.atlas) (cycleMap n) := by
  apply BoundaryPairing.AmbientGluing.smoothGluing (K := threeTorus.atlas) (p := id)
    (j := collarMap n)
  refine ⟨injective_id, threeTorus.atlas.id_local, ?_, ?_, ?_, ?_, fun x => x.elim,
      isQuotientMap_cycleMap n, AlternatingStrips.glued_of_same_image⟩
  · exact SmoothStructure.localDiffeo_of_sum _ _ _ (localDiffeomorph_stripMap pieceArc
        localDiffeomorph_pieceArc) (localDiffeomorph_stripMap bandArc localDiffeomorph_bandArc)
  · exact SmoothStructure.localDiffeo_of_sum_prod _ _ _ _
      (DiscreteProduct.prod_local_of_fibers _ _ _ (fun i => SmoothStructure.LocalDiffeo.prod torusAtlas.id_local (localDiffeomorph_pieceCollar (ArcCoordinates.next i))))
      (DiscreteProduct.prod_local_of_fibers _ _ _ (fun i => SmoothStructure.LocalDiffeo.prod torusAtlas.id_local (localDiffeomorph_bandCollar i)))
  · rintro (⟨i,x⟩|⟨i,x⟩) t
    · exact (Prod.ext rfl (pieceCollar_left (ArcCoordinates.next i) t) :
          (collarMap n ((leftEndpoint n i x), Band.neg t)) = cycleMap n
          (inl (((ArcCoordinates.next i), x), ClosedBand.left t))).trans
        (congrArg (fun v => cycleMap n ((pairedStrips n).collar.map (v, t))) (piece_left i x).symm)
    exact (Prod.ext rfl (bandCollar_left i t) : (collarMap n ((rightEndpoint n i x), Band.neg t)) =
        cycleMap n (inl ((i, x), ClosedBand.right t))).trans
        (congrArg (fun v => cycleMap n ((pairedStrips n).collar.map (v, t))) (piece_right i x).symm)
  · rintro (⟨i,x⟩|⟨i,x⟩) t
    · exact (Prod.ext rfl (pieceCollar_right i t) : (collarMap n ((leftEndpoint n i x),
              Band.pos t)) = cycleMap n (inr ((i, x), ClosedBand.right t))).trans
        (congrArg (fun v => cycleMap n ((pairedStrips n).collar.map (v, t))) (band_left i x).symm)
    exact (Prod.ext rfl (bandCollar_right i t) : (collarMap n ((rightEndpoint n i x), Band.pos t)) =
        cycleMap n (inr ((i, x), ClosedBand.left t))).trans
        (congrArg (fun v => cycleMap n ((pairedStrips n).collar.map (v, t))) (band_right i x).symm)

end AlternatingStrips
end

end OAI.Geometry.ExoticSphere.BoundaryFraming

namespace OAI.Geometry.ExoticSphere.BoundaryFraming.BoundaryCycles

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.TorusGluing Manifold.Gluing.PairedCylinder
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions Lattice.CableFilling Bars Bars.Pairing AlternatingStrips
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing AmbientGluing reflDiffeo)
set_option synthInstance.maxSize 8192

abbrev CycleIndex :=
  ArcCoordinates.ArcIndex 3 ⊕ (ArcCoordinates.ArcIndex 1 ⊕
      (ArcCoordinates.ArcIndex 2 ⊕ ArcCoordinates.ArcIndex 1))

abbrev cycleTori := (torusCopies 3).sum ((torusCopies 1).sum ((torusCopies 2).sum (torusCopies 1)))

def cycleLabels : Parametrization cycleTori CycleIndex :=
  (torusLabels 3).sum ((torusLabels 1).sum ((torusLabels 2).sum (torusLabels 1)))

def byCycle {X : Type} (a : ArcCoordinates.ArcIndex 3 → X) (b : ArcCoordinates.ArcIndex 1 → X)
    (c : ArcCoordinates.ArcIndex 2 → X) (d : ArcCoordinates.ArcIndex 1 → X) :
    CycleIndex → X :=
  Sum.elim a (Sum.elim b (Sum.elim c d))

def pieceForward : CycleIndex → Bool :=
  byCycle ![false, true, true, false] ![true, false] ![false, true, true] ![false, true]

def pieceAssignment : ComponentMap CycleIndex Slot where
  index := byCycle ![0, 3, 10, 6] ![1, 2] ![4, 7, 9] ![5, 8]
  matrix := byCycle ![1, positiveMatrix 2, ⟨-1, -1, 1, 2, rfl⟩, ⟨1, 1, -1, 0, rfl⟩] ![1, negativeMatrix 1] ![1, positiveMatrix 1, ⟨-1, 0, 1, 1, rfl⟩] ![1, TorusMatrix.invertSecond]

abbrev leftEnd : HandleMatch := inl (inl ())

abbrev rightEnd : HandleMatch := inl (inr ())

abbrev thirdEnd : HandleMatch := inr ()

abbrev firstBand : HandleMatch → Match := inl

abbrev secondBand : HandleMatch → Match := inr ∘ inl

abbrev thirdBand : HandleMatch → Match := inr ∘ inr ∘ inl

abbrev fourthBand : Fin 2 → Match := inr ∘ inr ∘ inr

def bandForward : CycleIndex → Bool :=
  byCycle ![true, true, false, true] ![true, false] ![true, false, false] ![true, false]

def bandAssignment : ComponentMap CycleIndex Match where
  index := byCycle ![firstBand leftEnd, fourthBand 0, thirdBand rightEnd, firstBand thirdEnd] ![firstBand rightEnd, secondBand thirdEnd] ![secondBand leftEnd, fourthBand 1, thirdBand leftEnd] ![secondBand rightEnd, thirdBand thirdEnd]
  matrix := byCycle ![1, ⟨0, -1, 1, 2, rfl⟩, ⟨-1, 0, 1, 1, rfl⟩, ⟨1, 1, -1, 0, rfl⟩] ![TorusMatrix.midpointReflection, 1] ![1, ⟨-1, 0, 1, 1, rfl⟩, TorusMatrix.swap] ![1, TorusMatrix.swap]

lemma pieceAssignment_bijective : Bijective pieceAssignment.index := by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

lemma bandAssignment_bijective : Bijective bandAssignment.index := by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

def pieceSlide :
    MarkedEquiv (Cylinder.manifold cycleTori) (cylinderBoundary cycleLabels) corridors charts :=
  (Cylinder.mapReflect cycleLabels pieceForward slotCharts pieceAssignment
      pieceAssignment_bijective).trans (Matching.cylinderEquiv AttachingRegions.realizes_gluing)

def bandSlide :
    MarkedEquiv (Cylinder.manifold cycleTori) (cylinderBoundary cycleLabels)
      (manifold Bars.gluing) charts :=
  (Cylinder.mapReflect cycleLabels bandForward Bars.charts bandAssignment
      bandAssignment_bijective).trans (Matching.cylinderEquiv Bars.realizes_gluing)

abbrev fourCycles :=
  (pairedStrips 3).sum ((pairedStrips 1).sum ((pairedStrips 2).sum (pairedStrips 1)))

abbrev boundaryLabels :=
  (cylinderBoundary (endpointLabels 3)).sum ((cylinderBoundary (endpointLabels 1)).sum
      ((cylinderBoundary (endpointLabels 2)).sum (cylinderBoundary (endpointLabels 1))))

private abbrev cycleStrips :=
  (stripManifold 3).sum ((stripManifold 1).sum ((stripManifold 2).sum (stripManifold 1)))

def stripLabels :=
  (endpointLabels 3).sum ((endpointLabels 1).sum ((endpointLabels 2).sum (endpointLabels 1)))

private def idSlide (n) :
    MarkedEquiv (pairedStrips n) (cylinderBoundary (endpointLabels n)) (pairedStrips n)
      (cylinderBoundary (endpointLabels n)) :=
  MarkedEquiv.id ..

private def separateStrips :
    MarkedEquiv fourCycles boundaryLabels (cycleStrips.sum cycleStrips)
      (cylinderBoundary stripLabels) :=
  ((idSlide 3).sum (((idSlide 1).sum (MarkedEquiv.swapMiddle (A := Cylinder.boundary
          (torusCopies 2)))).trans MarkedEquiv.swapMiddle)).trans MarkedEquiv.swapMiddle

private def regroupStrips :
    MarkedEquiv cycleStrips stripLabels (Cylinder.manifold cycleTori)
      (cylinderBoundary cycleLabels) :=
  ((MarkedEquiv.refl).sum (((MarkedEquiv.refl).sum (Cylinder.sumEquiv ..)).trans
        (Cylinder.sumEquiv ..))).trans (Cylinder.sumEquiv ..)

def framingSlide :=
  (separateStrips.trans (regroupStrips.sum regroupStrips)).trans (pieceSlide.sum bandSlide)

abbrev cyclePairings :=
  sumPairing (endpointPairing 3) (sumPairing (endpointPairing 1) (sumPairing (endpointPairing 2)
        (endpointPairing 1)))

def allMatchings :=
  (cyclicMatching 3).closedSum ((cyclicMatching 1).closedSum ((cyclicMatching 2).closedSum
        (cyclicMatching 1)))

lemma realizes_cyclePairings :
    allMatchings.Realizes boundaryLabels stripLabels Parametrization.empty cyclePairings :=
  (AlternatingStrips.realizes_matching 3).closedSum
    ((AlternatingStrips.realizes_matching 1).closedSum
      ((AlternatingStrips.realizes_matching 2).closedSum (AlternatingStrips.realizes_matching 1)))

abbrev actualPairing := BoundaryPairing.double Lattice.AttachingRegions.boundary

lemma realizes_actualPairing :
    (Matching.double AttachingRegions.Port).Realizes (cylinderBoundary AttachingRegions.charts)
      AttachingRegions.charts Parametrization.empty actualPairing :=
  Matching.realizes_double _

def seamIndex (x : Endpoint 3 ⊕ (Endpoint 1 ⊕ (Endpoint 2 ⊕ Endpoint 1))) : AttachingRegions.Port :=
    Sum.elim id id ((allMatchings.p.trans framingSlide.componentMap).index x)

def seamRoute :=
  allMatchings.inducedMap (Matching.double AttachingRegions.Port) framingSlide.componentMap
    seamIndex (fun _ => true)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem seamRoute_bijective : Bijective seamRoute.index := by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
lemma matching_commutes :
    allMatchings.Compatible (Matching.double AttachingRegions.Port) framingSlide.componentMap
      seamRoute (ComponentMap.id Empty) := by
  decide

lemma framingCompatibility :
    cyclePairings.Compatible actualPairing framingSlide.boundaryEquiv
      (stripLabels.diffeomorph AttachingRegions.charts seamRoute seamRoute_bijective)
      (reflDiffeo _) :=
  realizes_cyclePairings.transport_of_bijective realizes_actualPairing framingSlide.realizes
    (Parametrization.Realizes.id _) seamRoute_bijective matching_commutes

end

end OAI.Geometry.ExoticSphere.BoundaryFraming.BoundaryCycles

/-! ## The framing at the boundary of W and literal stationary equations -/

namespace OAI.Geometry.ExoticSphere.BoundaryFraming

open Set Filter Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.TorusGluing Manifold.Gluing.PairedCylinder
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions Lattice.CableFilling Bars Bars.Pairing Bars.Attachment
  AlternatingStrips BoundaryCycles
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
set_option synthInstance.maxSize 8192

abbrev Quad (X : Type) := X ⊕ (X ⊕ (X ⊕ X))

abbrev quad {n : ℕ} (A : OpenManifold n) := A.sum (A.sum (A.sum A))

def componentInclusion {X : Type} (i : Fin 4) : X → Quad X :=
  ![inl, inr ∘ inl, inr ∘ inr ∘ inl, inr ∘ inr ∘ inr] i

abbrev boundaryTori := quad threeTorus

abbrev CycleStrips (n : ℕ) := AlternatingStrips.StripSpace n ⊕ AlternatingStrips.StripSpace n

abbrev AllStrips := CycleStrips 3 ⊕ (CycleStrips 1 ⊕ (CycleStrips 2 ⊕ CycleStrips 1))

def stripProjection : AllStrips → Quad ThreeTorus :=
  Sum.map (cycleMap 3) (Sum.map (cycleMap 1) (Sum.map (cycleMap 2) (cycleMap 1)))

def stripGluing :
    cyclePairings.SmoothGluing fourCycles (CollaredManifold.ofBoundaryless boundaryTori.atlas)
      stripProjection :=
  (cycleGluing 3).sumClosed ((cycleGluing 1).sumClosed ((cycleGluing 2).sumClosed (cycleGluing 1)))

variable {K : Type} [TopologicalSpace K] {M : SmoothStructure K 3}

abbrev cutBoundary (K : Type) [TopologicalSpace K] :=
  CollarGluing corridors.collar (manifold Bars.gluing).collar K

variable (S : cutBoundary K)

def glueMap := Sum.elim S.i S.j

variable {S}
variable (D : S.Smooth M)

def pieceGluing :
    SmoothGluing (corridors.sum (manifold Bars.gluing)) actualPairing
      (CollaredManifold.ofBoundaryless M) (glueMap S) :=
  BoundaryPairing.doubleGluing _ _ _ D

def gluedFraming : boundaryTori.atlas.Diffeo M :=
  CollaredManifold.PreservesCollar.boundarylessDiffeo _
    (BoundaryCycles.framingCompatibility.lift_preservesCollar framingSlide.preservesCollar
      stripGluing (pieceGluing D))

lemma gluedFraming_apply (x : AllStrips) :
    gluedFraming D (stripProjection x) = glueMap S (framingSlide.homeomorph x) :=
  BoundaryCycles.framingCompatibility.commutes framingSlide.preservesCollar stripGluing
    (pieceGluing D) x

-- At the boundary of `BarAttachment`.
variable {Y0 Y M' : Type} [TopologicalSpace Y0] [TopologicalSpace M'] [TopologicalSpace Y]
  {k : SmoothStructure Y0 3} {z0 : CollarGluing vertical.collar horizontal.collar Y0}
 {h0' : z0.Smooth k} {u : Surgery.HandleAttachment h0' M' Y} {W : Type} [TopologicalSpace W]
variable (P : BarAttachment u W K)

def boundaryFraming : boundaryTori.atlas.Diffeo P.boundaryAtlas := gluedFraming P.compatibleAtlas

lemma boundaryFraming_apply (x : AllStrips) :
    boundaryFraming P (stripProjection x) = glueMap P.decomposition (framingSlide.homeomorph x) :=
  gluedFraming_apply ..

def pieceCoord (i : CycleIndex) (x : Manifold.TorusModel.Torus) (t : ClosedBand) :
    Cylinder.Space (tori Slot) :=
    ((pieceAssignment.index i, (pieceAssignment.matrix i).act x),
        if pieceForward i then t else ClosedBand.neg t)

lemma pieceSlide_apply (i x t) :
    pieceSlide.homeomorph (cycleLabels.chart i x, t) = pieceCoord i x t :=
  Cylinder.mapReflect_apply ..

def bandCoord (i : CycleIndex) (x : Manifold.TorusModel.Torus) (t : ClosedBand) :
    Cylinder.Space Bars.boundary :=
    (Bars.charts.chart (bandAssignment.index i) ((bandAssignment.matrix i).act x),
        if bandForward i then t else ClosedBand.neg t)

lemma bandSlide_apply (i x t) : bandSlide.homeomorph (cycleLabels.chart i x, t) = bandCoord i x t :=
  Cylinder.mapReflect_apply ..

open ArcCoordinates

structure FramingOnCycle (j : Fin 4) (n : ℕ) (f : ArcIndex n → CycleIndex) : Prop where
  on_piece : ∀ (i : ArcIndex n) (x : Manifold.TorusModel.Torus) (t : ClosedBand), boundaryFraming P (componentInclusion j (x, pieceArc i t)) = P.p (pieceCoord (f i) x t)
  on_band : ∀ (i : ArcIndex n) (x : Manifold.TorusModel.Torus) (t : ClosedBand), boundaryFraming P (componentInclusion j (x, bandArc i t)) = P.q (bandCoord (f i) x t)

lemma framing_first : FramingOnCycle P 0 3 inl := by
  constructor
  · intro i x t; exact (boundaryFraming_apply P (inl (inl ((i, x), t)))).trans (congrArg P.p (pieceSlide_apply (inl i) x t))
  · intro i x t; exact (boundaryFraming_apply P (inl (inr ((i, x), t)))).trans (congrArg P.q (bandSlide_apply (inl i) x t))

lemma framing_second : FramingOnCycle P 1 1 (inr ∘ inl) := by
  constructor
  · intro i x t; exact (boundaryFraming_apply P (inr (inl (inl ((i, x), t))))).trans (congrArg P.p (pieceSlide_apply (inr (inl i)) x t))
  · intro i x t; exact (boundaryFraming_apply P (inr (inl (inr ((i, x), t))))).trans (congrArg P.q (bandSlide_apply (inr (inl i)) x t))

lemma framing_third : FramingOnCycle P 2 2 (inr ∘ inr ∘ inl) := by
  constructor
  · intro i x t; exact (boundaryFraming_apply P (inr (inr (inl (inl ((i, x), t)))))).trans (congrArg P.p (pieceSlide_apply (inr (inr (inl i))) x t))
  · intro i x t; exact (boundaryFraming_apply P (inr (inr (inl (inr ((i, x), t)))))).trans (congrArg P.q (bandSlide_apply (inr (inr (inl i))) x t))

lemma framing_fourth : FramingOnCycle P 3 1 (inr ∘ inr ∘ inr) := by
  constructor
  · intro i x t; exact (boundaryFraming_apply P (inr (inr (inr (inl ((i, x), t)))))).trans (congrArg P.p (pieceSlide_apply (inr (inr (inr i))) x t))
  · intro i x t; exact (boundaryFraming_apply P (inr (inr (inr (inr ((i, x), t)))))).trans (congrArg P.q (bandSlide_apply (inr (inr (inr i))) x t))

end

end OAI.Geometry.ExoticSphere.BoundaryFraming

namespace OAI.Geometry.ExoticSphere

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Matrix
open Incidence
open ExoticSphere Manifold.Gluing Manifold.Surface
namespace BoundaryFraming.CycleSlots
open ArcCoordinates
noncomputable section

def fourthSlots : ArcIndex 1 → Incidence.Slot := ![9, 10]

end
end BoundaryFraming.CycleSlots

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Matrix
open Incidence
namespace BoundaryFraming.CycleSlots
open ArcCoordinates BoundaryCycles _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions Bars Bars.Attachment
  Manifold.TorusGluing Manifold.Gluing Manifold.Surface
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
def slotIndex : CycleIndex → Incidence.Slot := byCycle ![0, 1, 2, 3] ![4, 5] ![6, 7, 8] fourthSlots

theorem slotIndex_bijective : Function.Bijective slotIndex :=
  And.intro (by unfold Function.Injective; decide) (by unfold Function.Surjective; decide)

end
end BoundaryFraming.CycleSlots

end OAI.Geometry.ExoticSphere

import OAI.Geometry.ExoticSphere.CollarSlots.SimultaneousCuts
import OAI.Geometry.ExoticSphere.Excision.MarkedSeams
import OAI.Geometry.ExoticSphere.Excision.PlacementKernels
import OAI.Geometry.ExoticSphere.SlotAction.VacuumCompatibility
import OAI.Geometry.Skein.Collar.VacuumEvaluation
import OAI.Geometry.Skein.CutFamilies

/-!
We construct the marked seam squares in both orientations and lift them through the diagram
comparison.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare
open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open Skein.EnhancedSewing CollarSlots Skein.Collar Skein.SeamAction Skein.SeamGrammar

variable {h : PhaseMode}

lemma EmptySite.flat (q : EmptySite h) : q.a.Flat := by
  unfold BoundaryColor.Flat; rw [q.zero]; rfl

abbrev EmptySite.vacuum (q : EmptySite h) := ClosedExpression.vac q.a q.flat

lemma EmptySite.empty (q : EmptySite h) : q.vacuum = q.inducedLabel :=
  q.inducedLabel_unique _

lemma EmptySite.isVacuum (q : EmptySite h) (x : PhasedTangle q.a.site)
    (hx : (Skein.PhasedTangle.basedTangleEquiv _ x).field = 0) : q.inducedLabel.wire = x := by
  rw [← q.empty]
  exact ClosedExpression.wire_vac_zero q.a q.flat (by rw [q.zero]; rfl) x hx

structure SeamData (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) where
  cutFamily : CutFamily Y
  i : cutFamily.West
  j : cutFamily.East
  meets : cutFamily.compatible i j

namespace SeamData

variable {Y : Manifold.Collars.OrientedManifold 2}

abbrev ofSpan (h : PhaseMode) {P Q : BoundaryPiece Y} (S : Cutting P Q) : SeamData h Y :=
  ⟨S.cutFamily, (), (), trivial⟩

variable (r : SeamData h Y)

abbrev span := r.cutFamily.cutting r.meets

abbrev boundarySeam := r.cutFamily.splitDiagram h

abbrev band := r.cutFamily.cutAction h

abbrev rep := r.cutFamily.incidenceData h

abbrev lower := r.band.rename

abbrev vacuumSeam : VacuumSeam r.rep :=
  ⟨(0 : SurfacePoints h Y), rfl, r.i, r.j, r.meets⟩

abbrev emptySite (x : VacuumSeam.VacuumSlot r.rep) : EmptySite h :=
  ⟨r.rep.markedBoundary x.color, x.vacant⟩

abbrev emptySiteL := r.emptySite r.vacuumSeam.D

abbrev emptySiteT := r.emptySite r.vacuumSeam.E

abbrev emptySiteZ := r.emptySite r.vacuumSeam.Z

lemma isVacuumT : r.emptySiteT.inducedLabel.wire = emptyTangle := r.emptySiteT.isVacuum _ rfl

lemma isVacuumZ : r.emptySiteZ.inducedLabel.wire = emptyTangle := r.emptySiteZ.isVacuum _ rfl

abbrev markedSeam : MarkedSeam r.boundarySeam :=
  ⟨r.vacuumSeam.node, r.i, r.j, r.meets, r.emptySiteL.vacuum, r.emptySiteT.vacuum⟩

private abbrev EmptyLabel {x : TermContext r.boundarySeam.Slot} {c}
    (f : ActiveCat.mk x ⟶ ActiveCat.mk ctx⟦c⟧) :=
  r.rep.placementSystem.Realizable r.band.values (f.underlying.term (0 : Fin 1))

private lemma vA : r.EmptyLabel r.markedSeam.atA := by
  apply Realization.realizable
  intro _ _ h
  exact absurd h List.not_mem_nil

private lemma blankX : NullaryRealizable (r.band.values (SplitSeam.Key.west r.markedSeam.x)) :=
  ⟨.vac _ r.emptySiteL.a r.emptySiteL.flat, rfl⟩

private lemma blankY : NullaryRealizable (r.band.values (SplitSeam.Key.east r.markedSeam.y)) :=
  ⟨.vac _ r.emptySiteT.a r.emptySiteT.flat, rfl⟩

private lemma dvL : r.EmptyLabel r.markedSeam.atL := by
  apply Realization.realizable
  intro _ a h k e
  change a ∈ [.key (SplitSeam.Key.west r.markedSeam.x)] at h
  simp only [List.mem_singleton] at h
  subst a
  cases e
  exact r.blankX

private lemma dvT : r.EmptyLabel r.markedSeam.atT := by
  apply Realization.realizable
  intro _ a h k e
  change a ∈ [.key (SplitSeam.Key.east r.markedSeam.y)] at h
  simp only [List.mem_singleton] at h
  subst a
  cases e
  exact r.blankY

private lemma dvZ : r.EmptyLabel r.markedSeam.atZ := by
  apply Realization.realizable
  intro _ a h k e
  change a ∈ [.key (SplitSeam.Key.west r.markedSeam.x),
      .key (SplitSeam.Key.east r.markedSeam.y)] at h
  rw [List.mem_cons, List.mem_singleton] at h
  rcases h with rfl|rfl
  · cases e
    exact r.blankX
  · cases e
    exact r.blankY

private lemma empty_north : r.EmptyLabel r.markedSeam.north := by
  apply Realization.realizable
  intro _ a h k e
  change a ∈ [.var (0 : Fin 1) (), .key (SplitSeam.Key.east r.markedSeam.y)] at h
  rw [List.mem_cons, List.mem_singleton] at h
  rcases h with rfl|rfl
  · cases e
  · cases e
    exact r.blankY

private lemma empty_south : r.EmptyLabel r.markedSeam.south := by
  apply Realization.realizable
  intro _ a h k e
  change a ∈ [.var (0 : Fin 1) (), .key (SplitSeam.Key.east r.markedSeam.y)] at h
  rw [List.mem_cons, List.mem_singleton] at h
  rcases h with rfl|rfl
  · cases e
  · cases e
    exact r.blankY

private lemma empty_west : r.EmptyLabel r.markedSeam.west := by
  apply Realization.realizable
  intro _ a h k e
  change a ∈ [.key (SplitSeam.Key.west r.markedSeam.x), .var (0 : Fin 1) ()] at h
  rw [List.mem_cons, List.mem_singleton] at h
  rcases h with rfl|rfl
  · cases e
    exact r.blankX
  · cases e

private lemma empty_east : r.EmptyLabel r.markedSeam.east := by
  apply Realization.realizable
  intro _ a h k e
  change a ∈ [.key (SplitSeam.Key.west r.markedSeam.x), .var (0 : Fin 1) ()] at h
  rw [List.mem_cons, List.mem_singleton] at h
  rcases h with rfl|rfl
  · cases e
    exact r.blankX
  · cases e

variable (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

abbrev seamDiagram :=
  r.lower.preservesSlots.toPreservesCuts.pullObj E

abbrev pointedSquare := r.markedSeam.pointedSquare (r.seamDiagram E)

open CollarSlots.VacuumSeam

private abbrev liftedIndex (x : VacuumSlot r.rep) (a : MarkedSeam.NullaryOp x.slot)
    (ha : r.EmptyLabel a) :
    PointLift (pulledDiagram E) x.context where
  mark := (MarkedSeam.pt (r.seamDiagram E) a).hom
  indexEq := by
    rw [index_pulledDiagram, x.eq_rename_map r.band.values a.underlying ha]
    rfl

private lemma commutesWith (x y : VacuumSlot r.rep) (f : ActiveCat.mk x.slot ⟶ ActiveCat.mk y.slot)
    (hf : r.EmptyLabel f) (l : x.Line y) :
    (r.seamDiagram E).act f =
      (pulledDiagram E).map (realizedMap x y l).act := by
  change E.map _ = E.map (realizedMap x y l).inducesMap
  simp only [eq_rename_map x y l r.band.values f.underlying f.active hf]

def liftedSquare (k : StripSquare) :
    LiftedSquare (pulledDiagram E) (r.vacuumSeam.geometricSquare k) where
  A := r.liftedIndex E r.vacuumSeam.A _ r.vA
  L := r.liftedIndex E r.vacuumSeam.D _ r.dvL
  T := r.liftedIndex E r.vacuumSeam.E _ r.dvT
  Z := r.liftedIndex E r.vacuumSeam.Z _ r.dvZ
  north := (r.pointedSquare E).north
  west := (r.pointedSquare E).west
  east := (r.pointedSquare E).east
  south := (r.pointedSquare E).south
  commutesWith_north := Under.UnderMorphism.ext
    (r.commutesWith E r.vacuumSeam.A r.vacuumSeam.E _ r.empty_north (r.vacuumSeam.north k))
  commutesWith_east := Under.UnderMorphism.ext
    (r.commutesWith E r.vacuumSeam.E r.vacuumSeam.Z _ r.empty_east (r.vacuumSeam.east k))
  commutesWith_west := Under.UnderMorphism.ext
    (r.commutesWith E r.vacuumSeam.A r.vacuumSeam.D _ r.empty_west (r.vacuumSeam.west k))
  commutesWith_south := Under.UnderMorphism.ext
    (r.commutesWith E r.vacuumSeam.D r.vacuumSeam.Z _ r.empty_south r.vacuumSeam.south)

end SeamData
end Excision.ChamberSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Excision.ChamberSquare.Positive

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open Decomposition CollarSlots Skein.EnhancedSewing Skein.Collar SlotAction SlotAction.GluingSquare

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} (W : SlotAtlas O)
variable {h : PhaseMode} (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

abbrev seamDiagram := (W.rename h).preservesSlots.toPreservesCuts.pullObj E

abbrev pointedCategory (x : ContextPresentation Color) :
    PointLift (pulledDiagram E) (W.vacuumContext h x) where
  mark := (seamDiagram W E).contextPoints.point x.ctx
  indexEq := by
    rw [index_pulledDiagram, W.vacuum h x (LinearGrammar.vacuumMap _)]
    rfl

private theorem realizes_arrow (x y : ContextPresentation Color)
    {f : x.toInputs ⟶ y.toInputs} (hf : Inputs.Total f)
    (r : RealizedMap (W.vacuumContext h x) (W.vacuumContext h y))
    (eq : r.inducedMap = (W.rename h).functor.map (x.contextMap y f)) :
    (seamDiagram W E).contextPoints.pointed.totalMap x y hf =
      (Positive.pointedCategory W E x).arrow (Positive.pointedCategory W E y) r := by
  apply Under.UnderMorphism.ext
  change E.map _ = E.map r.inducesMap
  simp only [eq]

variable (b : Bool)

def liftedSquare : LiftedSquare (pulledDiagram E) (W.geometricSquare h b) where
  A := Positive.pointedCategory W E (Incidences' b)
  L := Positive.pointedCategory W E (Vertices' b)
  T := Positive.pointedCategory W E Bands'
  Z := Positive.pointedCategory W E (Ambient b)
  north := GluingSquare.toSlots (seamDiagram W E).contextPoints.pointed b
  west := GluingSquare.toVertices (seamDiagram W E).contextPoints.pointed b
  east := GluingSquare.fromSlots (seamDiagram W E).contextPoints.pointed b
  south := GluingSquare.fromVertices (seamDiagram W E).contextPoints.pointed b
  commutesWith_north := realizes_arrow W E _ _ _ _ (W.inducedMap_north h b)
  commutesWith_west := realizes_arrow W E _ _ _ _ (W.inducedMap_west h b)
  commutesWith_east := realizes_arrow W E _ _ _ _ (W.inducedMap_east h b)
  commutesWith_south := realizes_arrow W E _ _ _ _ (W.inducedMap_south h b)

abbrev pointedSquare := (liftedSquare W E b).pointedSquare

abbrev slotCategory (s : Incidence.Slot) :=
  (Positive.pointedCategory W E (GluingSquare.atom .band)).arrow
    (Positive.pointedCategory W E Bands') (W.slotInclusion h s)

lemma insertion (s : Incidence.Slot) :
    mapEnd (slotCategory W E s) = ho (GluingSquare.bandMap
        (seamDiagram W E).contextPoints.endAlgebra s) := by
  rw [GluingSquare.bandMap, ← run_signedColor]
  exact congrArg mapEnd (realizes_arrow W E _ _ (W.represents_entry s).total _
      (W.inducedMap_inlet h s)).symm

abbrev emptySite (W : SlotAtlas O) (h : PhaseMode) (c : Color) : EmptySite h :=
  ⟨W.collarInput h c, rfl⟩

end Excision.ChamberSquare.Positive

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Skein.SpatialAlgebra
open ExoticSphere.Decomposition Skein.EnhancedSewing ExoticSphere.CollarSlots Skein.Collar
  Skein.SeamAction ExoticSphere.Excision.ChamberSquare ExoticSphere.SlotAction

variable {h : PhaseMode}

namespace ExoticSphere.Excision.ChamberSquare.EmptySite

variable (q : EmptySite h) {D : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  (s : PointLift (pulledDiagram D) q.emptyContext)

lemma soliloquy_vacuum :
    D.closedTermValue (c := q.a) q.vacuum.erase = s.marker :=
  (congrArg (fun z : ClosedExpression q.a => D.closedTermValue (c := q.a) z.erase) q.empty).trans
    (q.nullary_eq s)

lemma image (x) (hx : q.inducedLabel.wire = x) :
    q.vacuum.wire = x := by rw [q.empty,hx]

end ExoticSphere.Excision.ChamberSquare.EmptySite

namespace ExoticSphere.Excision.ChamberSquare.Comparison

variable {F : GlobalDiagram h} {D : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
  (P : Comparison F D)
variable (q : EmptySite h) (s : PointLift (pulledDiagram D) q.emptyContext)
  (x : PhasedTangle q.a.site) (hx : q.inducedLabel.wire = x)

abbrev labelIso : DerivedIso (q.pointedChamber F x) s.atPointedCategory :=
  P.comparisonData.extendedSpan q.vacuum P.weakEquivalence P.we x s.marker (q.image x hx)
    (q.soliloquy_vacuum s)

lemma labelIso_eq : P.labelIso q s x hx = P.label q s x hx := by
  unfold labelIso label
  simp only [q.empty]

lemma direct_labelIso (S : ComparisonSpan F D) :
    (direct S).labelIso q s x hx =
      S.pointedSpan q.vacuum x s.marker (q.image x hx) (q.soliloquy_vacuum s) :=
  S.extendedSpan_id ..

end ExoticSphere.Excision.ChamberSquare.Comparison

variable {Y : Manifold.Collars.OrientedManifold 2} (r : SeamData h Y)

namespace ExoticSphere.Excision.ChamberSquare.SeamData

variable {F : GlobalDiagram h} {D} (Q : Comparison F D)

abbrev labelIsoT : DerivedIso (r.emptySiteT.pointedChamber F emptyTangle) (r.pointedSquare D).T :=
  Q.labelIso r.emptySiteT (r.liftedSquare D standardStripSquare).T emptyTangle r.isVacuumT

abbrev labelIsoZ : DerivedIso (r.emptySiteZ.pointedChamber F emptyTangle) (r.pointedSquare D).Z :=
  Q.labelIso r.emptySiteZ (r.liftedSquare D standardStripSquare).Z emptyTangle r.isVacuumZ

end ExoticSphere.Excision.ChamberSquare.SeamData

variable {o : HeightSplitting} {p : SeamDecomposition o} {O : WestComplement p} {W : SlotAtlas O}
variable {S : PhasePair} {R : S.Reflection} (M : EquivariantModel R)

lemma ExoticSphere.Excision.ChamberSquare.Positive.isVacuum (c) :
    (Positive.emptySite W h c).inducedLabel.wire = emptyTangle :=
  (Positive.emptySite W h c).isVacuum _ rfl

namespace Skein.Collar.EquivariantModel

abbrev classComparison (h : PhaseMode) : Comparison (S.globalDiagram h) (M.classDiagram h) :=
  .direct (M.comparisonSpan h)

lemma realization_label_eq (c) :
    (M.realization W h).label c =
      ((M.classComparison h).label (Positive.emptySite W h c)
        (Positive.pointedCategory W (M.classDiagram h) (ContextPresentation.atom c)) emptyTangle (Positive.isVacuum c)).hom := by
  rw [←Comparison.labelIso_eq, classComparison, Comparison.direct_labelIso]

  have e :
      IsIso (mapEnd ((M.comparisonSpan h).coreToGeometric (vacuumExpr W h c) emptyTangle
            (vacuumExpr_wire ..))) :=
    ((M.comparisonSpan h).coreToGeometricCert (vacuumExpr W h c) emptyTangle (vacuumExpr_wire ..)).isIso_hom
  rw [← cancel_epi (mapEnd ((M.comparisonSpan h).coreToGeometric (vacuumExpr W h c) emptyTangle
          (vacuumExpr_wire ..)))]
  erw [ComparisonSpan.glazed]
  exact (M.comparisonSpan h).toClassFiberRibbon_climb (vacuumExpr W h c) emptyTangle
    (vacuumExpr_wire ..) _
    ((M.realization W h).vac c) (M.vacuumExpr_atom c)

end Skein.Collar.EquivariantModel

namespace ExoticSphere.Excision.ChamberSquare.SquareComparison

variable (tn : DerivesOpposite) (sun : CoverGeneratedLocal (labelledDiagram (S.globalDiagram h)))
variable {D} (Q : Comparison (S.globalDiagram h) D)
variable {b : Bool} (g : CutPresentation W b r.span)

abbrev viaT :
    DerivedIso (Positive.pointedSquare W (M.classDiagram h) b).T (r.pointedSquare D).op.T :=
  oppositeIso (M.classComparison h) Q (R.mirror h) tn sun
    (Positive.liftedSquare W (M.classDiagram h) b).T (r.liftedSquare D standardStripSquare).T
    (g.reversedComparison (H := r.vacuumSeam)).slotMap (g.reversedComparison
        (H := r.vacuumSeam)).slot_bijective

abbrev viaZ :
    DerivedIso (Positive.pointedSquare W (M.classDiagram h) b).Z (r.pointedSquare D).op.Z :=
  oppositeIso (M.classComparison h) Q (R.mirror h) tn sun
    (Positive.liftedSquare W (M.classDiagram h) b).Z (r.liftedSquare D standardStripSquare).Z
    (g.reversedComparison (H := r.vacuumSeam)).unionMap (g.reversedComparison
        (H := r.vacuumSeam)).union_bijective

theorem squareEquivalence :
    SquareEquivalence (Positive.pointedSquare W (M.classDiagram h) b) (r.pointedSquare D).op
      (viaT r M tn sun Q g)
      (viaZ r M tn sun Q g) :=
  equivalent_of_comparison (M.classComparison h) Q (R.mirror h) tn sun
    (Positive.liftedSquare W (M.classDiagram h) b) (r.liftedSquare D standardStripSquare)
    (g.reversedComparison (H := r.vacuumSeam))

lemma onZ {v}
    (w : OppositeTransfer (R.mirror h)
      ((Positive.emptySite W h (.ambient b)).singleton emptyTangle)
      (r.emptySiteZ.singleton emptyTangle) g.unionMap v) :
    (M.realization W h).label (.ambient b) ≫ (viaZ r M tn sun Q g).hom =
      mapEnd v ≫ DerivedHom.opp (r.labelIsoZ Q).hom := by
  rw [M.realization_label_eq, SeamData.labelIsoZ, Comparison.labelIso_eq]
  exact singleton_comparison (M.classComparison h) Q (R.mirror h) tn sun
    (Positive.emptySite W h (.ambient b)) r.emptySiteZ (Positive.liftedSquare W (M.classDiagram h) b).Z (r.liftedSquare D standardStripSquare).Z
    emptyTangle emptyTangle (Positive.isVacuum _) r.isVacuumZ w
    (g.reversedComparison (H := r.vacuumSeam)).unionMap (g.reversedComparison (H := r.vacuumSeam)).union_bijective
    (g.reversedComparison_unionMap_component (H := r.vacuumSeam))

lemma onT (s) {v}
    (w : OppositeTransfer (R.mirror h)
      ((Positive.emptySite W h .band).singleton emptyTangle)
      (r.emptySiteT.singleton emptyTangle) (g.slot s) v) :
    ((M.realization W h).label .band ≫ ho (GluingSquare.bandMap
          (M.restrictedDiagram W h).contextPoints.endAlgebra s)) ≫
        (viaT r M tn sun Q g).hom =
      mapEnd v ≫ DerivedHom.opp (r.labelIsoT Q).hom := by

  rw [M.realization_label_eq, SeamData.labelIsoT, Comparison.labelIso_eq]
  erw [← Positive.insertion W (M.classDiagram h)]
  exact naturality_at_singleton (M.classComparison h) Q (R.mirror h) tn sun
    (Positive.emptySite W h .band) r.emptySiteT (Positive.pointedCategory W (M.classDiagram h) (ContextPresentation.atom .band))
    (Positive.liftedSquare W (M.classDiagram h) b).T (W.slotInclusion h s) (r.liftedSquare D standardStripSquare).T
    emptyTangle emptyTangle (Positive.isVacuum _) r.isVacuumT w
    (g.reversedComparison (H := r.vacuumSeam)).slotMap (g.reversedComparison (H := r.vacuumSeam)).slot_bijective
    (g.via_inlet (H := r.vacuumSeam) s)

end ExoticSphere.Excision.ChamberSquare.SquareComparison

end

end OAI.Geometry

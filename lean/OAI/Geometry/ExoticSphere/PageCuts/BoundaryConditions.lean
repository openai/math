import OAI.Geometry.ExoticSphere.PageCuts.SeparatingDiagrams
import OAI.Geometry.Skein.CollarWindows
import OAI.Geometry.Skein.Cylinder.BoundaryLabels

/-!
Identity placements identify the boundary conditions used on each side of the cut.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Collars.InteriorCuts Skein.SeamAction Skein.EnhancedSewing Skein.PhasedTangle
  Skein.Collar Skein.TangleCategory Skein.FramedFamily
open Manifold.Gluing Manifold.Cutting Set Function Filter

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

section

variable {M : Manifold.Collars.CollaredPiece 2}

structure BoundaryConditions (s : Background h M) (a : Field (Inner M)) : Prop where
  small : ∀ᶠ x in atInfinity M, a x = 0
  edge : ∀ᶠ z in nearBoundary M, MatchesBoundary M s.boundary.field a z

variable {s : Background h M} {a : Field (Inner M)}

lemma BoundaryConditions.like (t : BoundaryConditions s a) (x : DecoratedTangle s) :
    x.field =ᶠ[cocompact M.inside.X] a :=
  off_compact M ((x.trivialAtInfinity.and t.small).mono fun _ h => h.1.trans h.2.symm)
    ((x.collar.and t.edge).mono fun _ h =>
      (gaugePull_cancel (strip_here M _).bij.2).mp (h.1.trans h.2.symm))

def BoundaryConditions.create (t : BoundaryConditions s a) {b : Field (Inner M)}
    (g : CompatibleField h (Inner M) s.phases b) (e : b =ᶠ[cocompact M.inside.X] a) :
      DecoratedTangle s :=
  realize g ((e.filter_mono (atInfinity_le M)).trans t.small)
    ((((nearBoundary_tends M).eventually e).and t.edge).mono fun _ h =>
      (gaugePull_mono h.1).trans h.2)

lemma BoundaryConditions.forget (t : BoundaryConditions s a) :
    BoundaryConditions s.forget (makeField a.frame 1) where
  small := t.small.mono fun _ h => Fiber.ext (by have := congrArg Fiber.frame h; exact this) rfl
  edge := t.edge.mono fun _ h => MatchesBoundary.sep.mpr ⟨(MatchesBoundary.sep.mp h).1, rfl⟩

end

variable (d : Bool) (p : SurfacePoints h Y)

abbrev endpointDiagram : BoundaryColor h := (standardPage d Y).markedBoundary d p

abbrev endpointAction : BoundaryColor h :=
  intervalColor (BoundaryPiece.sideMarking d p false) (BoundaryPiece.sideMarking d p true)

private abbrev middle : Field (cylinder Y) :=
  (endpointDiagram d p).region.baseline (endpointDiagram d p).boundaryData.sideLabels

private lemma west_ok : BoundaryConditions (endpointDiagram d p).background (middle d p) :=
  ⟨(endpointDiagram d p).boundaryData.small, (endpointDiagram d p).boundaryData.collar⟩

private lemma slots (y : Y.X) (t : Band) :
    (endpointDiagram d p).region.slot (y, t) = (y, seamX d (Skein.SeamGrammar.deep d t)) :=
  congrFun (standardPage_rise d Y) (y, _)

private lemma vanishes_at_infinity : ∀ᶠ y in cocompact Y.X, ∀ t, middle d p (y, t) = 0 := by
  filter_upwards [(boundaryOfBeads p).trivialAtInfinity] with y hy t
  unfold middle CollaredRegion.baseline
  by_cases e : (y, t) ∈ range (endpointDiagram d p).region.slot
  · obtain ⟨⟨z, u⟩, e⟩ := e
    have k : labelField ((endpointDiagram d p).boundaryData.sideLabels (side u)) z = 0 := by
      have zy : z = y := congrArg Prod.fst ((slots d p z u).symm.trans e)
      subst z
      change labelField (BoundaryPiece.sideMarking d p _) y = 0
      unfold BoundaryPiece.sideMarking; split; rfl; exact hy.2
    rw [← e, CollaredRegion.extendByZero_slot]
    erw [k, extendConstant_zero, send_zero]
  · exact CollaredRegion.extendByZero_core _ e

private lemma vacuum_iso (y : Y.X) (t : OpenUnit) :
    middle d p (y, seamX (!d) t) = 0 := by
  apply CollaredRegion.extendByZero_core
  rintro ⟨⟨z, u⟩, e⟩
  rw [slots] at e
  have eq := congrArg (fun w => w.2.val) e
  generalize Skein.SeamGrammar.deep d u = v at eq
  cases d <;> simp [seamX] at eq <;> linarith [t.2.2, v.2.2]

private lemma free : ∃ a : OpenUnit, ∀ t : OpenUnit, t < a → ∀ y,
    middle d p (y, seamX d t) = gaugePull (cylinder Y) Prod.fst 1 (labelField p)
      (y, seamX d t) := by
  obtain ⟨a, h⟩ := (west_ok d p).edge
  let r := (standardPage d Y).collarMap
  have rc : Prod.fst ∘ r = Prod.fst := by dsimp [r]; rw [standardPage_rise]; rfl
  refine ⟨a, fun t ht y => ?_⟩
  have hr : LocalDiffeoAt (Y.toOpenManifold.prod openUnitInterval) (cylinder Y) r (y, t) :=
    strip_here (endpointDiagram d p).region.chamber _
  rw [← show r (y, t) = (y, seamX d t) from congrFun (standardPage_rise d Y) (y, t)]
  apply (gaugePull_cancel (g := 1) hr.bij.2).mp
  rw [Skein.Cylinder.pullField_comp hr.smoothAt smoothAt_fst, rc]
  exact h _ ht

private lemma east_ok : BoundaryConditions (endpointAction d p).background (middle d p) where
  small := Skein.Cylinder.atInfinity_cylinder.mpr (vanishes_at_infinity d p)
  edge := by
    have : T2Space (Y.toOpenManifold.sum Y.toOpenManifold).X :=
      Y.cylinder.orientedBoundary.hausdorff
    change ∀ᶠ z in nearBoundary Y.cylinder, MatchesBoundary Y.cylinder
      (boundaryOfBeads (Skein.Cylinder.ends.toPointUnionOp.disjointUnion (BoundaryPiece.sideMarking d p false) (BoundaryPiece.sideMarking d p true))).field _ z
    rw [Skein.Cylinder.ends_disjointUnion]

    obtain ⟨a, h⟩ := free d p
    refine ⟨a, ?_⟩
    rintro ⟨(y|y),t⟩ ht
    · apply (Skein.Cylinder.fromBoundary_inl ..).mpr
      rw [show ClosedBand.innerLeft t = seamX true t from Subtype.ext
        (show t.val - 1 = -1 + _ by ring)]
      cases d
      · exact (vacuum_iso false _ _ _).trans (congrFun (gaugePull_zero (A := cylinder Y)
              (B := Y.toOpenManifold) Prod.fst) _).symm
      · exact h t ht _
    · apply (Skein.Cylinder.fromBoundary_inr ..).mpr
      rw [show ClosedBand.innerRight t = seamX false t from Subtype.ext
        (show -(t.val - 1) = 1 - _ by ring)]
      cases d
      · exact h t ht _
      · exact (vacuum_iso true _ _ _).trans (congrFun (gaugePull_zero (A := cylinder Y)
              (B := Y.toOpenManifold) Prod.fst) _).symm

def endpointUnary : Unary (endpointDiagram d p).background (endpointAction d p).background where
  placements _ := ⟨id, by cases d <;> exact Manifold.Orientation.PreservesOrientation.identity _, injective_id⟩
  disjoint_ranges := fun _ _ h => (h rfl).elim
  gauges _ := 1
  gaugeOn _ := .refl
  insert x := (east_ok d p).create (x ()).compatible ((west_ok d p).like _)
  insertRaw x :=
    let a := unphasedDecoratedTangle (endpointDiagram d p).background.forget (x ())
    ((east_ok d p).forget.create a.compatible ((west_ok d p).forget.like a)).tangle
  pull_insert _ _ := gaugePull_id (A := cylinder Y) _
  pull_insertRaw _ _ := pullFrame_id (A := cylinder Y) _
  insert_eq_off _ _ x h := (h (mem_iUnion.mpr ⟨(), x, rfl⟩)).elim
  insertRaw_eq_off _ _ x h := (h (mem_iUnion.mpr ⟨(), x, rfl⟩)).elim
  underlying_insert _ := rfl

end PageCuts

end

end OAI.Geometry.ExoticSphere

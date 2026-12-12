import OAI.Geometry.ExoticSphere.BallEvaluation.Colorings
import OAI.Geometry.ExoticSphere.MarkedBall
import OAI.Geometry.ExoticSphere.SectorOverlap
import OAI.Geometry.Skein.ProductTorusFilling

/-!
# Evaluating the marked pair of tori in a ball

The two fillings for the marked class and twice the vacuum have the same exterior.
Inside the ball we compare their labels by pulling each filling back along the ball chart.
If the two marked tori lie entirely inside, their label is four times the unit for the empty link.

A diffeomorphism to the standard sphere would give such an enclosing ball.
`BallEvaluation.Sphere.marked_eq_four_smul_vacuum` then identifies the marked class
with four times the vacuum in the closed skein module.
-/

namespace OAI.Geometry.ExoticSphere.BallEvaluation

open Function Set Skein Skein.BallOperations
open Skein.Khovanov.SignedOperations (diagrams)
open scoped _root_.Manifold _root_.Topology ContDiff

noncomputable section

section Fillings

open Skein.SeparatingCut Skein.CoreLoop Skein.CoreLoop.ClosedEvaluation
open Skein.DiskReading Skein.Sector Skein.Sector.Region
open Skein.Sector.Meridian Skein.Sector.Meridian.Arc
open Skein.BallSplitting Skein.Unlabelled
open ParallelCore CapEvaluation
open SectorClosure (pairedProfile semicircle)

/-! ## Gluing framed fillings and moving their sheets -/

namespace FramedIsotopy

variable {S : Ambient} {A B C : Region S}

def AgreeOnFrames (p q : Unlabelled.Filling A) : Prop := EqOn p.val.frame q.val.frame A.carrier

lemma agree_of_equiv {p q : Unlabelled.Filling A} (h : Filling.Reparametrization p.val q.val) :
    AgreeOnFrames p q :=
  (show EqOn _ _ A.carrier from p.puncturedRegion_eq_carrier ▸ h.frame)

lemma equiv_of_agree {p q : Unlabelled.Filling A} (h : AgreeOnFrames p q) :
    Filling.Reparametrization p.val q.val :=
  Filling.Reparametrization.of_agree (p.prop.trans q.prop.symm) h

lemma trans {p q r : Unlabelled.Filling A} (h : AgreeOnFrames p q) (i : AgreeOnFrames q r) :
    AgreeOnFrames p r :=
  fun _ m => (h m).trans (i m)

lemma refl (p : Unlabelled.Filling A) : AgreeOnFrames p p := fun _ _ => rfl

lemma symm {p q : Unlabelled.Filling A} (h : AgreeOnFrames p q) : AgreeOnFrames q p :=
  fun _ m => (h m).symm

lemma move {p q : Unlabelled.Filling A} (e : AgreeOnFrames p q) (m : PositiveDiffeomorph S)
    (h : m.SupportedIn A.freeRegion) :
    AgreeOnFrames (p.move m h) (q.move m h) :=
  agree_of_equiv (Filling.Reparametrization.push m h (equiv_of_agree e))

open Skein.Unlabelled.Filling (glue)

lemma sew (w : Region.Gluing A B C) {p p' : Unlabelled.Filling A} {q q' : Unlabelled.Filling B}
    (a : AgreeOnFrames p p') (b : AgreeOnFrames q q') :
    AgreeOnFrames (glue w p q) (glue w p' q') :=
  agree_of_equiv (w.reparametrization (equiv_of_agree a) (equiv_of_agree b))

lemma move_left (w : Region.Gluing A B C) (p : Unlabelled.Filling A) (q : Unlabelled.Filling B)
    (m : PositiveDiffeomorph S) (h : m.SupportedIn A.freeRegion) :
    AgreeOnFrames (glue w (p.move m h) q) ((glue w p q).move m (h.mono w.left_free_subset)) :=
  agree_of_equiv (w.moveReparametrization_left p.val q.val m h)

lemma reverse (w : Region.Gluing A B C) (p : Unlabelled.Filling A) (q : Unlabelled.Filling B) :
    AgreeOnFrames (glue w p q) (glue w.rev q p) := by
  intro x v
  obtain a | b := w.cover ▸ v
  · exact (w.glueFilling_left _ _ x a).self_of_nhds.trans
      (w.rev.glueFilling_right _ _ x a).self_of_nhds.symm
  · exact (w.glueFilling_right _ _ x b).self_of_nhds.trans
      (w.rev.glueFilling_left _ _ x b).self_of_nhds.symm

lemma move_right (w : Region.Gluing A B C) (p : Unlabelled.Filling A) (q : Unlabelled.Filling B)
    (m : PositiveDiffeomorph S) (h : m.SupportedIn B.freeRegion) :
    AgreeOnFrames (glue w p (q.move m h)) ((glue w p q).move m (h.mono w.right_free_subset)) :=
  trans (trans (reverse w p _) (move_left w.rev q p m h))
    (FramedIsotopy.move (symm (reverse w p q)) m (h.mono w.right_free_subset))

private abbrev exterior {S : Ambient} (T : FramedTube S.X) (p : ℝ) (h : p < 1) :=
  (fullSlice S).piece.complement (tubeRegion T p h)

private lemma exterior_empty {T : FramedTube S.X} {p : ℝ} {h : p < 1} :
    TrivialBoundary (FramedIsotopy.exterior T p h) :=
  TrivialBoundary.idle

private lemma glue_exterior (T : FramedTube S.X) (p : ℝ) (h : p < 1) :
    Region.Gluing (tubeRegion T p h) (FramedIsotopy.exterior T p h) (fullSlice S).piece := by
  refine gluing_with_complement TrivialBoundary.idle
    (⟨?_, ?_⟩ : TrivialBoundary (fullSlice S).piece) (full_free.symm ▸ subset_univ _)
  · exact fun _ i => (i.2 (full_free.symm ▸ mem_univ _)).elim
  · exact fun _ i => (i.2 (full_free.symm ▸ mem_univ _)).elim

private def exteriorSheet {S : Ambient} (T : FramedTube S.X) (p : ℝ) (h : p < 1) :
    Unlabelled.Filling (FramedIsotopy.exterior T p h) :=
  ⟨(TrivialBoundary.empty exterior_empty).underlying, rfl⟩

private lemma within_whole {S : Ambient} (m : PositiveDiffeomorph S) :
    m.SupportedIn (ClosedEvaluation.fullSlice S).piece.freeRegion := by
  rw [full_free]
  intro x a
  exact (a trivial).elim

lemma extend_move {T : FramedTube S.X} {R : ℝ} {i : R < 1}
    (p : Unlabelled.Filling (tubeRegion T R i))
    (m : PositiveDiffeomorph S) (h : m.SupportedIn (tubeRegion T R i).freeRegion)
    (v : m.SupportedIn (fullSlice S).piece.freeRegion) :
    AgreeOnFrames (extendByEmpty (p.move m h)) ((extendByEmpty p).move m v) :=
  move_left (glue_exterior T R i) p (exteriorSheet ..) m h

lemma extension_agree {T : FramedTube S.X} {R : ℝ} {i : R < 1}
    {p q : Unlabelled.Filling (tubeRegion T R i)}
    (h : AgreeOnFrames p q) : AgreeOnFrames (extendByEmpty p) (extendByEmpty q) :=
  sew (glue_exterior T R i) h (FramedIsotopy.refl (exteriorSheet ..))

lemma eq_of_agree {p q : Unlabelled.Filling (fullSlice S).piece} (e : AgreeOnFrames p q) :
    p = q := by
  apply Subtype.ext
  apply Filling.ext (p.prop.trans q.prop.symm)
  apply FramedSubmanifold.ext_frame
  funext x
  exact e (full_carrier.symm ▸ mem_univ x)

end FramedIsotopy

namespace Surfaces

variable {S : Ambient} {T : FramedTube S.X} {J : Band}
    {w : closedRegion T Tube.tubeRadius ⊆ S.gap J.lo J.hi}
    {D : PhasedBoundaryLink Tube.tubeRadius}
    (F : SectorDrawing (S := S) T D semicircle.complement)
    (G : SectorDrawing (S := S) T D semicircle)
    (u : F.underlying.slots = []) (v : G.underlying.slots = [])
    (B : EvaluationBall T J w D)
    (i : PairEnclosure.LocalizedPair (T := T) (K := sectorWall T) F G)

lemma sheet_eq_move :
    let p := (Gluing.localizedFilling F G u v B i).val.val.sheet
    let q := (Gluing.closedFilling F G u v).val.sheet
    p = ((q.pushforward i.secondMotion.chart).pushforward i.firstMotion.chart).pushforward
      B.motion.chart := by
  let Q := semicircle.completes_complement.phasedGluing T Tube.tubeRadius_lt_one D D
  let a : Unlabelled.Filling _ := ⟨F.underlying, u⟩
  let b : Unlabelled.Filling _ := ⟨G.underlying, v⟩
  let p := Filling.glue Q a b
  let first_support := i.first_supported.within.mono Q.left_free_subset
  let second_support := i.second_supported.within.mono Q.right_free_subset
  have left :=
    FramedIsotopy.move_left Q a (b.move i.secondMotion i.second_supported.within)
      i.firstMotion i.first_supported.within
  have right := FramedIsotopy.move_right Q a b i.secondMotion i.second_supported.within
  have glued := FramedIsotopy.trans left (FramedIsotopy.move right i.firstMotion first_support)
  have move_first := FramedIsotopy.extend_move (p.move i.secondMotion second_support) _
    first_support (FramedIsotopy.within_whole (S := S) _)
  have move_second := FramedIsotopy.extend_move p _ second_support
    (FramedIsotopy.within_whole (S := S) _)
  have extended :=
    FramedIsotopy.trans (FramedIsotopy.trans (FramedIsotopy.extension_agree glued) move_first)
      (FramedIsotopy.move move_second i.firstMotion (FramedIsotopy.within_whole (S := S) _))
  exact congrArg (fun p : Unlabelled.Filling (fullSlice S).piece =>
    p.val.sheet.pushforward B.motion.chart) (FramedIsotopy.eq_of_agree extended)

/-- Localizing both sectors and gluing them moves the closed sheet by a
diffeomorphism that preserves the orientation. -/
lemma exists_move_support :
    ∃ M : PositiveDiffeomorph S, (Gluing.localizedFilling F G u v B i).val.val.sheet.support =
      M.f '' (Gluing.closedFilling F G u v).val.sheet.support := by
  refine ⟨i.secondMotion.trans (i.firstMotion.trans B.motion), ?_⟩
  rw [sheet_eq_move, FramedSubmanifold.pushforward_diff_support _ B.motion.f,
      FramedSubmanifold.pushforward_diff_support _ i.firstMotion.f,
      FramedSubmanifold.pushforward_diff_support _ i.secondMotion.f]
  rw [Set.image_image, Set.image_image]
  rfl

end Surfaces

/-! ## Restricting a filling to a ball chart -/

namespace BallRestriction

variable {S : Ambient} {f : EmbeddedBall S.orientation} {L : FramedLink}
    {s : Unlabelled.Filling (fullSlice S).piece}
    (a : WithFixedExterior f L s)

private lemma no_holes : a.prop.1.innerFilling.list.holes = [] := rfl

def restrict : NullaryDrawing L := LowArityDrawing.nullary a.prop.1.innerFilling.list (no_holes a)

lemma restrict_eq :
    LowArityDrawing.labeledNullary (restrict a) S.ballData = a.prop.1.innerFilling :=
  IndexedFilling.list_inj (LowArityDrawing.reconstruct_nullary _ (no_holes a)).symm

lemma restrict_evaluation :
    (LowArityDrawing.labeledNullary (restrict a) S.ballData).list.evaluation =
      ballEvaluation a := by
  rw [restrict_eq]

/-- On the closed disk the restricted framing agrees with the pullback of the original one. -/
lemma restrict_frame {x : AmbientSpace} (h : x ∈ closedDisk 4) :
    (restrict a).surface.frame x = (a.val.val.sheet.pushforward f.chart.symm).frame x := by
  let b := a.prop.1
  exact (SheetGluing.inside (C := disk 4) (D := closedDisk 4) Metric.isOpen_ball
      Metric.isClosed_closedBall Metric.ball_subset_closedBall b.pull_matches_cone h).self_of_nhds

lemma restrict_support {x : AmbientSpace} (h : x ∈ closedDisk 4) :
    x ∈ (restrict a).surface.support ↔ f.chart x ∈ a.val.val.sheet.support := by
  rw [← FramedSubmanifold.frame_ne, restrict_frame a h, FramedSubmanifold.frame_ne]
  exact a.val.val.sheet.mem_pushforward f.chart.symm (f.disk_subset_source h)

end BallRestriction

namespace Components

lemma mem_restrictedSupport {K : FramedLink} (P : NullaryDrawing K) (x : AmbientSpace) :
    x ∈ EulerShift.ballSurface P ↔ x ∈ P.surface.support ∧ x ∈ closedDisk 4 := by
  simp [EulerShift.ballSurface, PuncturedSurface.exteriorSurface, PuncturedSurface.outside,
    PuncturedSurface.ballInteriors]

end Components

namespace ClosedTori.Evaluation

open Components Components.Colorings
open Skein.SignedMovie

/-! ## Evaluation by the number of components -/

/-- The coloring formula for a nonempty family of components of Euler characteristic zero.
Distinguish one component to apply the formula, then include it in the count. -/
lemma eval_eq_pow_two {ι : Type} [Fintype ι] (d : NullaryDrawing FramedLink.empty)
    (f : Decomposition (EulerShift.ballSurface d) ι) (p : Nonempty ι) :
    nullaryValue d = (2 ^ Fintype.card ι : ℂ) •
      EmptyBoundary.unitLabel (L := FramedLink.empty) rfl diagrams := by
  classical
  let i : ι := p.some
  let M := f.part i
  let X := {j : ι // j ≠ i}
  let L (j : X) := f.part j.val
  have e : EulerShift.ballSurface d = M ∪ ⋃ j, L j := by
    rw [f.cover]
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inl hj
      · exact Or.inr (mem_iUnion_of_mem (⟨j, hji⟩ : X) hj)
    · rintro (hx | hx)
      · exact mem_iUnion_of_mem i hx
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion_of_mem j.val hj
  let parts : SplitComponents (EulerShift.ballSurface d) M X :=
    { remainder := ⋃ j, L j
      components :=
        { part := L
          cover := rfl
          disjoint h := f.disjoint (Subtype.val_injective.ne h)
          compact_part _ := f.compact_part _
          connected_part _ := f.connected_part _
          eulerChar_part_zero _ := f.eulerChar_part_zero _ }
      eq_union := e
      disjoint := by
        rw [Set.disjoint_left]
        intro x hx hx'
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
        exact Set.disjoint_left.mp (f.disjoint j.prop.symm) hx hj
      compact := f.compact_part _
      eulerChar_zero := f.eulerChar_part_zero _ }
  have card : Fintype.card X + 1 = Fintype.card ι := by
    let g : Option X ≃ ι :=
      { toFun x := x.elim i Subtype.val
        invFun x := if h : x = i then none else some ⟨x, h⟩
        left_inv := fun x => by
          cases x with
          | none => simp
          | some x => simp [x.prop]
        right_inv x := by by_cases h : x = i <;> simp [h] }
    rw [← Fintype.card_congr g]
    simp
  obtain ⟨_, _, value, coeff⟩ :=
    Colorings.exists_ball_evaluation (L := FramedLink.empty) rfl diagrams (f.part_nonempty i)
      parts (neg_eq_zero.mpr f.eulerChar_zero.2)
  rw [← card, pow_succ]
  exact coeff (f.connected_part i) ▸ value

end ClosedTori.Evaluation

open CapEvaluation.DegreeZero MarkedBall
open MarkedSectors.BasisLabeling.Generators (torus doubleVacuum)
open InsetTube (markedTube)
open scoped Cap

namespace EmbeddedTori

/-! ## The two fillings with common exterior -/

variable (B : MarkedBall.EvaluationBall)

private lemma single_no_slots : doubleVacuum.val.complementReading.underlying.slots = [] := by
  change SectorPhase.turnbackLift.underlying.slots = _
  rw [SectorPhase.turnbackLift_filling]
  rfl

abbrev exteriorSheet : Unlabelled.Filling (fullSlice ClosedSkein.region).piece :=
  Gluing.exteriorReference B

private abbrev identityPlacement {S : Ambient} {T : FramedTube S.X}
    (D : PhasedBoundaryLink Tube.tubeRadius) :
    PairEnclosure.LocalizedPair (S := S) (T := T) (K := sectorWall T)
      (D.sectorId (S := S) T Tube.tubeRadius_lt_one semicircle.complement)
      (D.sectorId (S := S) T Tube.tubeRadius_lt_one semicircle) := by
  refine ⟨.refl _, PositiveDiffeomorph.isotopicIn_refl,
    .refl _, PositiveDiffeomorph.isotopicIn_refl, ?_, ?_⟩
  · change Localization.LocalizedIn ((D.sectorId (S := S) T Tube.tubeRadius_lt_one
      semicircle.complement).underlying.push (.refl S)
      PositiveDiffeomorph.isotopicIn_refl.within) _
    rw [Filling.push_refl]
    have h : (D.sectorId (S := S) T Tube.tubeRadius_lt_one
        semicircle.complement).underlying.slots = [] := rfl
    exact ⟨by simp [h], fun x _ => rfl⟩
  · change Localization.LocalizedIn ((D.sectorId (S := S) T Tube.tubeRadius_lt_one
      semicircle).underlying.push (.refl S) PositiveDiffeomorph.isotopicIn_refl.within) _
    rw [Filling.push_refl]
    have h : (D.sectorId (S := S) T Tube.tubeRadius_lt_one
        semicircle).underlying.slots = [] := rfl
    exact ⟨by simp [h], fun x _ => rfl⟩

private abbrev pairPlacement :
    PairEnclosure.LocalizedPair (S := ClosedSkein.region) (T := markedTube)
      (K := sectorWall markedTube) torus.val.complementReading torus.val.semicircleReading :=
  identityPlacement _

abbrev enclosedPair : WithFixedExterior B.ball (boundaryLink B) (exteriorSheet B) :=
  Gluing.localizedFilling torus.val.complementReading torus.val.semicircleReading rfl rfl B
    pairPlacement

abbrev enclosedTorus : WithFixedExterior B.ball (boundaryLink B) (exteriorSheet B) :=
  Gluing.localizedFilling doubleVacuum.val.complementReading doubleVacuum.val.semicircleReading
    single_no_slots rfl B doubleVacuum.val.localization

def pairDiagram := BallRestriction.restrict (enclosedPair B)

def singleTorusDiagram := BallRestriction.restrict (enclosedTorus B)

private lemma eval_restrict {K : FramedLink} {b : EmbeddedBall ClosedSkein.region.orientation}
    {t : Unlabelled.Filling (fullSlice ClosedSkein.region).piece} (a : WithFixedExterior b K t) :
    ballEvaluation a = SignedMovie.nullaryValue (BallRestriction.restrict a) := by
  rw [← BallRestriction.restrict_evaluation, Filling.evaluation_list]
  exact (Khovanov.SignedOperations.movieData.validExtension.nullary_eq
      (BallRestriction.restrict a) ..).trans (Khovanov.SignedOperations.nullary_eq _)

/-- The marked label in the ambient label group is the value of the restricted pair. -/
lemma eval_pair :
    includeLabel ClosedSkein.region.ballData (boundaryLink B) (requiredDegree B)
      (ballLabel B torus) = SignedMovie.nullaryValue (pairDiagram B) := by
  let x := torus.val.complementReading
  let y := torus.val.semicircleReading
  have e (i : PairEnclosure.LocalizedPair
      (K := sectorWall markedTube (S := ClosedSkein.region)) x y) :=
    SectorOverlap.innerEvaluation_eq_sectorEvaluation B x y SectorOverlap.semicircle_interlaces
      (Khovanov.DiagramOperations.disk_compatible Khovanov.SignedOperations.movieData) i
  change includeLabel _ _ _ (projectLabel _ (PairEnclosure.LocalizedPair.innerEvaluation x y B _)) =
    _
  rw [e (toSectorPair torus).localization, ← e pairPlacement]
  exact (Gluing.readLocal_eq_ballEvaluation x y rfl rfl B pairPlacement
      (Khovanov.DiagramOperations.hasEulerShift Khovanov.SignedOperations.movieData)
      torus.val.degree_zero).trans (eval_restrict (enclosedPair B))

lemma eval_single :
    includeLabel ClosedSkein.region.ballData (boundaryLink B) (requiredDegree B)
      (ballLabel B doubleVacuum) = SignedMovie.nullaryValue (singleTorusDiagram B) :=
  (Gluing.readLocal_eq_ballEvaluation _ _ _ _ B _ (Khovanov.DiagramOperations.hasEulerShift
        Khovanov.SignedOperations.movieData) doubleVacuum.val.degree_zero).trans
    (eval_restrict (enclosedTorus B))

private lemma linear_combination_map_eq_zero_iff {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (i : Injective f) {u v : M} {a b : N}
    (h : f u = a) (g : f v = b) (x y c : ℂ) :
    x • (c • u) + y • v = 0 ↔ x • (c • a) + y • b = 0 := by
  rw [← map_eq_zero_iff f i, map_add, map_smul, map_smul, map_smul, h, g]

/-- Inclusion of the required homogeneous degree preserves the kernel. The single-torus
diagram represents twice the vacuum, so its coefficient here is halved. -/
lemma eval_eq_zero_iff (x y : ℂ) :
    vacuumMarkMap B (x, y) = 0 ↔
      x • ((2 : ℂ)⁻¹ • SignedMovie.nullaryValue (singleTorusDiagram B)) +
        y • SignedMovie.nullaryValue (pairDiagram B) = 0 := by
  let G := includeLabel ClosedSkein.region.ballData (boundaryLink B) (requiredDegree B)
  have i : Injective G :=
    LeftInverse.injective (g := projectLabel B) (fun x => DirectSum.component.lof_self ..)
  exact linear_combination_map_eq_zero_iff G i (eval_single B) (eval_pair B) x y _

/-! ## Supports of the moved sheets -/
abbrev pairSheet := (enclosedPair B).val.val.sheet

abbrev singleSheet := (enclosedTorus B).val.val.sheet

def torusLocus (s : Bool) : Set ClosedSkein.region.X :=
  range (markedTube.sliceMap (parallelPoint s))

private lemma glue_pair_eq_parallelPair {S : Ambient} (T : FramedTube S.X) :
    (Gluing.closedFilling
      (pairedProfile.sectorId (S := S) T Tube.tubeRadius_lt_one semicircle.complement)
      (pairedProfile.sectorId (S := S) T Tube.tubeRadius_lt_one semicircle) rfl rfl).val.sheet =
      Tube.Filling.parallelPair T := by
  change (completeSector (pairedProfile.sectorId (S := S) T Tube.tubeRadius_lt_one
    semicircle.complement).underlying).sheet = _
  rw [completeSector_id_sheet]
  exact PhasedBoundaryLink.torusSheet_cores T Tube.outerRadius_lt_tubeRadius
    (Tube.Filling.closedPair_framed T)

private lemma pair_eq_parallelPair :
    (Gluing.closedFilling torus.val.complementReading torus.val.semicircleReading
      rfl rfl).val.sheet = Tube.Filling.parallelPair markedTube :=
  glue_pair_eq_parallelPair (S := ClosedSkein.region) markedTube

private lemma glue_single_eq_productTorus {S : Ambient} (T : FramedTube S.X) :
    (Tube.Filling.extendByEmpty (Tube.VacuumLine.coreGluing.glueFilling
      (Tube.AuxiliaryTorus.complementarySector T Tube.outerRadius_lt_tubeRadius
        Tube.tubeRadius_lt_one)
      (Tube.AuxiliaryTorus.mainSector T Tube.outerRadius_lt_tubeRadius
        Tube.tubeRadius_lt_one))).sheet =
      Tube.AuxiliaryTorus.productTorus T Tube.outerRadius_lt_tubeRadius :=
  ProductTorus.sheet_filling T Tube.outerRadius_lt_tubeRadius Tube.tubeRadius_lt_one

private lemma single_eq_productTorus :
    (Gluing.closedFilling doubleVacuum.val.complementReading doubleVacuum.val.semicircleReading
      single_no_slots rfl).val.sheet =
      Tube.AuxiliaryTorus.productTorus markedTube Tube.outerRadius_lt_tubeRadius := by
  change (Tube.Filling.extendByEmpty (Tube.VacuumLine.coreGluing.glueFilling
    SectorPhase.turnbackLift.underlying
    (Tube.AuxiliaryTorus.mainSector (S := ClosedSkein.region) markedTube
      Tube.outerRadius_lt_tubeRadius Tube.tubeRadius_lt_one))).sheet = _
  rw [SectorPhase.turnbackLift_filling]
  exact glue_single_eq_productTorus (S := ClosedSkein.region) markedTube

lemma exists_move_single :
    ∃ M : PositiveDiffeomorph ClosedSkein.region, (singleSheet B).support =
      M.f ''
        (Tube.AuxiliaryTorus.productTorus markedTube Tube.outerRadius_lt_tubeRadius).support := by
  obtain ⟨m, w⟩ :=
    Surfaces.exists_move_support doubleVacuum.val.complementReading
      doubleVacuum.val.semicircleReading single_no_slots rfl B doubleVacuum.val.localization
  rw [single_eq_productTorus] at w
  exact ⟨m, w⟩

lemma singleSheet_closed_torus :
    IsClosed (singleSheet B).support ∧ Nonempty (Skein.Torus ≃ₜ (singleSheet B).support) := by
  obtain ⟨M, h⟩ := exists_move_single B
  let d := Tube.AuxiliaryTorus.torusHomeomorph (S := ClosedSkein.region) markedTube
    Tube.outerRadius_lt_tubeRadius Tube.tubeRadius_lt_one
  let f : Skein.Torus ≃ₜ (singleSheet B).support :=
    d.trans (M.chart.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource
        (Set.subset_univ _) h.symm)
  exact ⟨(isCompact_iff_compactSpace.mpr (Homeomorph.compactSpace f)).isClosed, ⟨f⟩⟩

lemma supports_agree_outside (x : ClosedSkein.region.X) (h : x ∉ B.ball.inside) :
    (x ∈ (singleSheet B).support ↔ x ∈ (pairSheet B).support) := by
  rw [← FramedSubmanifold.frame_ne, ← FramedSubmanifold.frame_ne]
  change ((enclosedTorus B).val.val.frame x ≠ 0 ↔ (enclosedPair B).val.val.frame x ≠ 0)
  exact ((enclosedTorus B).property.2 (show x ∈ (fullSlice ClosedSkein.region).piece.carrier \
        B.ball.inside from ⟨full_carrier.symm ▸ mem_univ _, h⟩)).trans
    ((enclosedPair B).property.2 ⟨full_carrier.symm ▸ mem_univ _, h⟩).symm ▸ Iff.rfl

private lemma move_refl_move {S : Ambient} (s : FramedSubmanifold AmbientSpace S.X 2)
    (m : PositiveDiffeomorph S) :
    ((s.pushforward (PositiveDiffeomorph.refl S).chart).pushforward
        (PositiveDiffeomorph.refl S).chart).pushforward m.chart = s.pushforward m.chart := by
  change ((s.pushforward (Manifold.PartialDiffeomorph.refl AmbientSpace S.X)).pushforward
    (Manifold.PartialDiffeomorph.refl AmbientSpace S.X)).pushforward m.chart = s.pushforward m.chart
  rw [FramedSubmanifold.pushforward_refl, FramedSubmanifold.pushforward_refl]

lemma pairSheet_eq_move :
    pairSheet B =
      (Tube.Filling.parallelPair (S := ClosedSkein.region) markedTube).pushforward
        B.motion.chart := by
  let a := pairPlacement
  have h :=
    Surfaces.sheet_eq_move torus.val.complementReading torus.val.semicircleReading (u := rfl)
      (v := rfl) B a
  change pairSheet B = _ at h
  erw [pair_eq_parallelPair] at h
  change pairSheet B =
    (((Tube.Filling.parallelPair (S := ClosedSkein.region) markedTube).pushforward
      (PositiveDiffeomorph.refl ClosedSkein.region).chart).pushforward
      (PositiveDiffeomorph.refl ClosedSkein.region).chart).pushforward B.motion.chart at h
  exact h.trans (move_refl_move (S := ClosedSkein.region) _ B.motion)

abbrev component (i : Bool) : Set ClosedSkein.region.X := B.motion.f '' torusLocus i

end EmbeddedTori

namespace TorusComponents

open EmbeddedTori

open SectorClosure.Degree (sectorAroundPi)

variable (B : MarkedBall.EvaluationBall)

def overlapRegion : Set ClosedSkein.region.X := B.motion.f '' sectorWall markedTube

lemma union_eq_support : component B false ∪ component B true = (pairSheet B).support := by
  erw [pairSheet_eq_move, FramedSubmanifold.pushforward_diff_support _ B.motion.f,
      Tube.Filling.parallelPair, FramedSubmanifold.union_support]
  change component B false ∪ component B true = B.motion.f '' (⋃ j : Bool,
      (markedTube.parallelTorus (parallelPoint j)).support)
  have e :
      (⋃ j : Bool, (markedTube.parallelTorus (parallelPoint j)).support) = torusLocus false ∪
        torusLocus true := by
    rw [show (⋃ j : Bool, (markedTube.parallelTorus (parallelPoint j)).support) =
        ⋃ j : Bool, torusLocus j from
      iUnion_congr (fun j => markedTube.parallelTorus_support (parallelPoint j))]
    ext
    simp
  erw [e, Set.image_union]

lemma nonempty_homeomorph_torus {S : Ambient} (T : FramedTube S.X) (i : Bool) :
    Nonempty (Skein.Torus ≃ₜ range (T.sliceMap (parallelPoint i))) := by
  let f := T.sliceMap (parallelPoint i)
  have p : Injective f :=
    fun x y t => congrArg Prod.fst (T.chart.injOn_source (T.mem_source ..) (T.mem_source ..) t)
  exact ⟨((T.continuous_sliceMap _).isClosedEmbedding p).isEmbedding.toHomeomorph⟩

lemma compact_connected (i : Bool) : IsCompact (component B i) ∧ IsConnected (component B i) := by
  obtain ⟨f⟩ := nonempty_homeomorph_torus (S := ClosedSkein.region) markedTube i
  exact ⟨(isCompact_iff_compactSpace.mpr (Homeomorph.compactSpace f)).image B.motion.f.continuous,
      (isConnected_iff_connectedSpace.mpr (f.surjective.connectedSpace f.continuous)).image _
      B.motion.f.continuous.continuousOn⟩

lemma disjoint : Disjoint (component B false) (component B true) := by
  refine disjoint_left.mpr (fun w v k => ?_)
  obtain ⟨y, v, rfl⟩ := v
  obtain ⟨_, z, k⟩ := k
  unfold torusLocus at z v
  have g := markedTube.parallelTorus_disj (parallelPoint_ne Bool.false_ne_true)
  rw [markedTube.parallelTorus_support, markedTube.parallelTorus_support] at g
  exact disjoint_left.mp g v ((show _ = y from B.motion.f.injective k) ▸ z)

lemma mem_pair_support_iff (x : AmbientSpace) (h : x ∈ closedDisk 4) :
    x ∈ EulerShift.ballSurface (pairDiagram B) ↔ B.ball.chart x ∈ component B false ∪
      component B true := by
  rw [union_eq_support, Components.mem_restrictedSupport, pairDiagram, and_iff_left h,
      BallRestriction.restrict_support (enclosedPair B) h]

lemma mem_single_support_iff (x : AmbientSpace) (h : x ∈ closedDisk 4) :
    x ∈ EulerShift.ballSurface (singleTorusDiagram B) ↔ B.ball.chart x ∈
      (singleSheet B).support := by
  rw [Components.mem_restrictedSupport, singleTorusDiagram, and_iff_left h,
      BallRestriction.restrict_support (enclosedTorus B) h]

/-- In the tube coordinates the overlap cuts an arc times a circle out of each torus. -/
private lemma isConnected_sector_inter_torus {S : Ambient} (T : FramedTube S.X) (i : Bool) :
    IsConnected (sectorAroundPi.closedSector T Tube.tubeRadius ∩
      range (T.sliceMap (parallelPoint i))) := by
  let ρ := Tube.tubeRadius
  let a := sectorAroundPi
  have p : IsConnected a.closedArc :=
    (isConnected_Icc (a := a.lo) (b := a.hi) a.pos.le).image _ Circle.exp.continuous.continuousOn
  have h : (parallelPoint i).val ∈ Metric.closedBall (0 : Euclidean 2) ρ := by
    rw [mem_closedBall_zero_iff, parallelPoint_norm]
    norm_num [ρ, Tube.tubeRadius]
  have v : a.closedSector T ρ ∩ range (T.sliceMap (parallelPoint i)) =
      T.sliceMap (parallelPoint i) '' (a.closedArc ×ˢ (univ : Set Circle)) := by
    ext x
    constructor
    · rintro ⟨⟨⟨w, y, z⟩, c, e⟩, x, rfl⟩
      have hsrc : ((w, y), z) ∈ T.chart.source :=
        (standard_source T).mp (product_subset_source T Tube.tubeRadius_lt_one ⟨trivial, c.2⟩)
      have u : x.1 = w :=
        (congrArg (fun p : TorusTube => p.1.1)
          (T.chart.injOn_source hsrc (T.mem_source ..) (show T.chart _ = _ from e))).symm
      exact ⟨x, ⟨u.symm ▸ c.1, trivial⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, p, rfl⟩
      exact ⟨mem_image_of_mem (standard T) (show (x, y, (parallelPoint i).val) ∈
        a.closedArc ×ˢ closedTube ρ from ⟨p.1, h⟩), mem_range_self _⟩
  rw [v]
  exact (p.prod (show IsConnected (univ : Set Circle) from isConnected_univ)).image _
    (T.continuous_sliceMap _).continuousOn

lemma isConnected_overlap (i : Bool) : IsConnected (overlapRegion B ∩ component B i) := by
  change IsConnected (B.motion.f '' (sectorWall markedTube (S := ClosedSkein.region)) ∩
    B.motion.f '' range (markedTube.sliceMap (parallelPoint i)))
  rw [← Set.image_inter (show Injective (⇑B.motion.f) from B.motion.f.injective)]
  exact (isConnected_sector_inter_torus (S := ClosedSkein.region) markedTube i).image
    (⇑B.motion.f) B.motion.f.continuous.continuousOn

end TorusComponents

end Fillings

open Skein.SignedMovie
open Skein.EulerShift (ballSurface)
open SectorClosure (pairedProfile)
open CapEvaluation.DegreeZero (boundaryLink)
open Components.Colorings (Decomposition)
open EmbeddedTori TorusComponents MarkedBall
open scoped Cap

variable (B : MarkedBall.EvaluationBall)

/-- The rim avoids the marked sheet exactly when it misses both tori. -/
private lemma rimAvoidsSheet_iff :
    RimAvoidsSheet B ↔ Disjoint B.ball.boundary (component B false ∪ component B true) := by
  have h : pairedProfile.torusSheet (S := ClosedSkein.region) InsetTube.markedTube =
      Tube.Filling.parallelPair (S := ClosedSkein.region) InsetTube.markedTube :=
    Sector.Meridian.PhasedBoundaryLink.torusSheet_cores _
      ParallelCore.Tube.outerRadius_lt_tubeRadius
      (Tube.Filling.closedPair_framed (S := ClosedSkein.region) _)
  unfold RimAvoidsSheet
  rw (transparency := .default) [h, ← pairSheet_eq_move B, ← union_eq_support B]

namespace TorusPair

/-!
## The kernel of the ball evaluation

When both tori lie inside the ball, the boundary link is empty. A single torus
evaluates to twice the unit for the empty link, and the pair evaluates to four times
that unit. The vacuum is represented locally by half the single-torus label.
Thus the linear combination with vacuum coefficient $x$ and marked coefficient
$y$ vanishes exactly when $x + 4y = 0$.
-/

lemma eulerChar_component_zero (i : Bool) :
    Topology.AlexanderSpanier.HasEuler (component B i) 0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_torus (S := ClosedSkein.region) InsetTube.markedTube i
  exact Topology.AlexanderSpanier.hasEuler_homeomorph (e.trans (B.motion.f.toHomeomorph.image _))
    Retiming.EulerGrading.torus_euler_eq_zero

private lemma rim_eq_empty (h : ∀ i : Bool, component B i ⊆ B.ball.inside) :
    boundaryLink B = FramedLink.empty := by
  apply MarkedBall.rim_eq_empty
  exact (rimAvoidsSheet_iff B).2
    (B.ball.inside_disj_boundary.symm.mono subset_rfl (union_subset (h false) (h true)))

/-- Pull the component decomposition back to the standard ball. Each connected
component of Euler characteristic zero contributes a factor of two. -/
lemma eval_eq_pow_two {L : FramedLink} (D : NullaryDrawing L) (u : L = FramedLink.empty)
    {M : Set ClosedSkein.region.X} {ι : Type} [Fintype ι] (p : Nonempty ι)
    (f : Decomposition M ι) (t : M ⊆ B.ball.inside)
    (b : ∀ x ∈ closedDisk 4, x ∈ ballSurface D ↔ B.ball.chart x ∈ M) :
    nullaryValue D = (2 ^ Fintype.card ι : ℂ) •
      EmptyBoundary.unitLabel (L := L) (congrArg (fun k => k.sheet.support) u) diagrams := by
  subst L
  have image_eq : B.ball.chart '' ballSurface D = M := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (b x ((Components.mem_restrictedSupport _ _).1 hx).2).mp hx
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := t hy
      exact mem_image_of_mem B.ball.chart ((b x (Metric.ball_subset_closedBall hx)).mpr hy)
  have in_source : ballSurface D ⊆ B.ball.chart.source :=
    fun x hx => B.ball.disk_subset_source ((Components.mem_restrictedSupport _ _).1 hx).2
  have in_target (i : ι) : f.part i ⊆ B.ball.chart.target :=
    (f.part_subset i).trans (t.trans (B.ball.inside_sub.trans B.ball.body_sub_target))
  let H := B.ball.chart.toOpenPartialHomeomorph
  let pullback : Decomposition (ballSurface D) ι :=
    { part i := B.ball.chart.symm '' f.part i
      cover := by
        rw [← image_iUnion]
        erw [← f.cover, ← image_eq]
        exact (B.ball.chart.toPartialEquiv.symm_image_image_of_subset_source in_source).symm
      disjoint {i j} hij := by
        rw [Set.disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
        have e := B.ball.chart.symm.injOn_source (in_target j hz) (in_target i hy) heq
        exact Set.disjoint_left.mp (f.disjoint hij) hy (e ▸ hz)
      compact_part i :=
        (f.compact_part i).image_of_continuousOn (B.ball.chart.symm.continuousOn.mono (in_target i))
      connected_part i :=
        (f.connected_part i).image _ (B.ball.chart.symm.continuousOn.mono (in_target i))
      eulerChar_part_zero i :=
        Topology.AlexanderSpanier.hasEuler_homeomorph
          (H.symm.homeomorphOfImageSubsetSource (in_target i) rfl) (f.eulerChar_part_zero i) }
  exact ClosedTori.Evaluation.eval_eq_pow_two _ pullback p

private lemma linear_combination_eq_zero_iff {M : Type} [AddCommGroup M] [Module ℂ M]
    (x y : ℂ) (U V W : M) (a : U = (4 : ℂ) • W) (b : V = (2 : ℂ) • W) (h : W ≠ 0) :
    x • (2 : ℂ)⁻¹ • V + y • U = 0 ↔ x + 4 * y = 0 := by
  rw [a, b, inv_smul_smul₀ (by norm_num), smul_smul, ← add_smul, smul_eq_zero, mul_comm y,
    or_iff_left h]

/-- If both tori lie in the ball, the kernel on the two labels is the line $x + 4y = 0$. -/
lemma eval_eq_zero_iff (t : ∀ i : Bool, component B i ⊆ B.ball.inside) (x y : ℂ) :
    vacuumMarkMap B (x, y) = 0 ↔ x + 4 * y = 0 := by
  have hlink := TorusPair.rim_eq_empty B t
  have hempty : EmptyBoundary.IsEmptyLink (K := boundaryLink B) := by
    rw [hlink]
    rfl
  let unit := EmptyBoundary.unitLabel (L := boundaryLink B) hempty diagrams
  have inside := union_subset (t false) (t true)
  let pair : Decomposition (component B false ∪ component B true) Bool :=
    { part := component B
      cover := by
        ext
        simp
      disjoint {i j} h := by
        cases i <;> cases j
        · exact (h rfl).elim
        · exact TorusComponents.disjoint B
        · exact (TorusComponents.disjoint B).symm
        · exact (h rfl).elim
      compact_part i := (compact_connected B i).1
      connected_part i := (compact_connected B i).2
      eulerChar_part_zero i := eulerChar_component_zero B i }
  have hpair : nullaryValue (pairDiagram B) = (4 : ℂ) • unit := by
    simpa [unit, show (2 : ℂ) ^ 2 = 4 by norm_num] using
      eval_eq_pow_two B (pairDiagram B) hlink ⟨false⟩ pair inside (mem_pair_support_iff B)

  let N := (singleSheet B).support
  obtain ⟨_, ⟨e⟩⟩ := singleSheet_closed_torus B
  let single : Decomposition N Unit :=
    { part := fun _ => N
      cover := by
        ext
        simp
      disjoint {i j} h := (h (Subsingleton.elim i j)).elim
      compact_part _ := isCompact_iff_compactSpace.mpr e.compactSpace
      connected_part _ := isConnected_iff_connectedSpace.mpr
        (e.surjective.connectedSpace e.continuous)
      eulerChar_part_zero _ := Topology.AlexanderSpanier.hasEuler_homeomorph e
        Retiming.EulerGrading.torus_euler_eq_zero }
  have single_inside : N ⊆ B.ball.inside := by
    intro z hz
    by_contra hout
    apply hout
    apply inside
    rw [union_eq_support]
    exact (supports_agree_outside B z hout).mp hz
  have hsingle : nullaryValue (singleTorusDiagram B) = (2 : ℂ) • unit := by
    simpa [unit] using eval_eq_pow_two B (singleTorusDiagram B) hlink ⟨()⟩ single
      single_inside (mem_single_support_iff B)
  exact (EmbeddedTori.eval_eq_zero_iff B x y).trans
    (linear_combination_eq_zero_iff x y _ _ unit hpair hsingle
      (EmptyBoundary.unitLabel_ne_zero (L := boundaryLink B) hempty diagrams))

end TorusPair

namespace Sphere

/-!
## The relation forced by a diffeomorphism

A diffeomorphism to the standard sphere gives a ball whose boundary misses the
marked sheet. Each torus meets the interior along the overlap of the two sectors.
By connectedness, both lie entirely inside the ball. Gluing the resulting local
relation back into the manifold gives the corresponding relation in the closed
skein module.
-/

/-- A connected torus meeting the interior cannot leave the ball without meeting its rim. -/
lemma tori_subset_ball (h : RimAvoidsSheet B) (i : Bool) : component B i ⊆ B.ball.inside := by
  have avoids := (rimAvoidsSheet_iff B).1 h
  have both : component B i ⊆ component B false ∪ component B true := by
    cases i
    · exact subset_union_left
    · exact subset_union_right
  have cover : component B i ⊆ B.ball.inside ∪ B.ball.bodyᶜ := by
    intro x hx
    by_cases hbody : x ∈ B.ball.body
    · rcases B.ball.body_eq ▸ hbody with hin | hrim
      · exact Or.inl hin
      · exact (Set.disjoint_left.mp avoids hrim (both hx)).elim
    · exact Or.inr hbody
  obtain ⟨x, hx, hi⟩ := (isConnected_overlap B i).1
  exact (compact_connected B i).2.isPreconnected.subset_left_of_subset_union
    B.ball.inside_open B.ball.body_closed.isOpen_compl
    (Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ (B.ball.inside_sub h₁))
    cover ⟨x, hi, B.image_subset_interior hx⟩

/-- A diffeomorphism to the standard four-sphere forces the marked class to equal
four times the vacuum. The diffeomorphism need not preserve orientation. -/
lemma marked_eq_four_smul_vacuum (f : CappedManifold ≃ₘ⟮𝓡 4, 𝓡 4⟯ FourSphere) :
    ClosedSkein.marked = (4 : ℂ) • ClosedSkein.vacuum := by
  obtain ⟨B, h⟩ := exists_ball_rimAvoidsSheet_of_diffeomorph ClosedSkein.Torus.markedCut f
  have local_eq : vacuumMarkMap B (-4, 1) = 0 :=
    (TorusPair.eval_eq_zero_iff B (tori_subset_ball B h) _ _).mpr (by norm_num)
  have closed_eq := attach_vacuumMarkMap B (-4, 1)
  rw [local_eq, map_zero] at closed_eq
  dsimp only at closed_eq
  rw [one_smul, neg_smul] at closed_eq
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg, add_comm]
  exact closed_eq.symm

end Sphere

end

end OAI.Geometry.ExoticSphere.BallEvaluation

import OAI.Geometry.ExoticSphere.Charge.CablePlacement
import OAI.Geometry.ExoticSphere.Charge.EquatorialCover
import OAI.Geometry.ExoticSphere.Charge.ExteriorSquare
import OAI.Geometry.ExoticSphere.Charge.HandleAction

/-!
Matching the two eastern boundary placements identifies the handle and cable coefficients of the
cap.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
set_option maxHeartbeats 30000
open OAI.Algebra.BigradedComplex Skein.EnhancedSewing Decomposition ExteriorAction Diagonal
  Skein.VacuumPlacement OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
  OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule Collar Sweep
open Manifold.Cutting Width.PageSeries Handle

variable {X : TangleCategories} {L : PhaseLift X} {T : Manifold.Collars.CollaredPiece 2}

variable {K : Skein.BallOperations} {Q : FilmEvaluation K L.phased} (s : Detection.SewnEvaluation Q)
variable {r : HeightSplitting} {p : SeamDecomposition r} {b : BarDecomposition p}
  {c : CapDecomposition b} {e : EastCharts c}

variable (δ : CategoryAction L.phased .lifted)

abbrev envelopingComparison (T : Manifold.Collars.CollaredPiece 2) :=
  (envelopingEquiv δ.algebraAction).tensor (id (vacuumAlgebra L.phased T))

lemma envelopingComparison_iso (o : ReflectionNaturality L.phased)
    (T : Manifold.Collars.CollaredPiece 2) :
    (envelopingComparison δ T).IsIso :=
  (envelopingEquiv_iso δ.algebraAction o).tensor (isIso_id _)

variable (h : SplitCover pageUnion T e.barCharts.page.toCollaredPiece)

def coefficientAction (o : ReflectionNaturality L.phased) :=
  (envelopingComparison_iso δ o T).inv ≫ₜ h.compositeAction s δ.algebraAction

lemma comparison_comp_coefficientAction (o : ReflectionNaturality L.phased) :
    envelopingComparison δ T ≫ₜ coefficientAction s δ h o =
      h.compositeAction s δ.algebraAction := by
  rw [coefficientAction, ← assoc, IsIso.left, id_comp]

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.includeLeft
  CategoryTheory.BigradedDG.Morita.includeRight pushforward coefficientAction envelopingEquiv
  unionMap inverseUnion comp
  tensor pointedClass MarkedClass.compose CategoryTheory.BigradedDG.Morita.DGAlgebra.tensor

lemma restrict_handle (o : ReflectionNaturality L.phased) :
    (Diagonal.firstFactor _).algebraClass ≫ₜ (CategoryTheory.BigradedDG.Morita.includeLeft _
        _).algebraClass ≫ₜ coefficientAction s δ h o =
      unionMap δ.algebraAction ≫ₜ pushforward L.phased h.leftInclusion ≫ₜ lastPageMap s e := by
  erw [← h.restrict_positive s δ.algebraAction, ← comparison_comp_coefficientAction s δ h o,
      envelopingComparison,
    ← assoc (CategoryTheory.BigradedDG.Morita.includeLeft _ _).algebraClass ((envelopingEquiv δ.algebraAction).tensor _), first_tensor,
    assoc, ← assoc (CategoryTheory.BigradedDG.Morita.includeRight _ _).algebraClass, envelopingEquiv, doubleMap_top,
    assoc, ← assoc (unionMap δ.algebraAction), unionMap_inverseUnion, id_comp]

lemma restrict_raw_action (o : ReflectionNaturality L.phased)
    {C : CategoryTheory.BigradedDG.Morita.DGAlgebra}
      (k : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass C (vacuumAlgebra L.phased T)) :
    (raw δ.algebraAction).tensor k ≫ₜ coefficientAction s δ h o =
      (placementMap δ.algebraAction).tensor k ≫ₜ h.compositeAction s δ.algebraAction := by
  rw [← comparison_comp_coefficientAction s δ h o, ← assoc, envelopingComparison, ← tensor_comp,
      comp_id]
  rfl

private lemma cancel {X Y : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {f : CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass X Y} (a : f.IsIso)
    {z w : MarkedClass Y CategoryTheory.BigradedDG.Morita.scalarAlgebra} (p : f.pointedClass ⋈ₘ z =
        f.pointedClass ⋈ₘ w) :
    z = w := by
  have r := congrArg (a.inv.pointedClass ⋈ₘ ·) p
  rwa [← MarkedClass.assoc, ← MarkedClass.assoc, ← pointedClass_comp, a.right, pointedClass_id,
      MarkedClass.unit_compose, MarkedClass.unit_compose] at r

lemma restrict_diagonal (o : ReflectionNaturality L.phased) :
    (coefficientAction s δ h o).pointedClass ⋈ₘ vacuumClass s e =
      externalProduct (diagonalClass (PageTensor L.phased))
        (regularClass (vacuumAlgebra L.phased T)) := by
  apply cancel (envelopingComparison_iso δ o T)
  rw [← MarkedClass.assoc, ← pointedClass_comp, comparison_comp_coefficientAction,
      h.restrict_composite δ s o, envelopingComparison, externalProduct_seq,
    pointedClass_id, MarkedClass.unit_compose, envelopingEquiv, doubleMap_old _ _ (inverseUnion_iso δ.algebraAction)]

variable {s} {F : SweepHypotheses L} {E : CategoryTheory.BigradedDG.Morita.DGAlgebra}
  {m : ParameterLocalization (SlotAlgebra L.phased) E}
variable {σ : Width.PageRows L.phased e}

structure TraceCompatibility (F : SweepHypotheses L) (σ : Width.PageRows L.phased e)
    (h : SplitCover pageUnion T e.barCharts.page.toCollaredPiece) where
  sweeps : DisjointPages e.barCharts.page.toCollaredPiece
  denominators_eq : Coefficients.denominators σ = traceMap F sweeps '' Handle.denominators
  placement_eq (i) : (pageInclusion i).comp h.leftInclusion = sweeps.embeddings i

variable (t : SweepData F m) (p₀ : TraceCompatibility F σ h)
open MvPolynomial (X)

private lemma handle_branch_eq (a : BoundaryLoop) :
    (ribbon a).comp h.leftInclusion = (slotInclusion a.2).comp (p₀.sweeps.embeddings a.1) := by
  rw [← p₀.placement_eq]; rfl

attribute [local irreducible] tensorTrace traceMap

include t in
lemma map_handle_trace (i) :
    (pushforward L.phased h.leftInclusion).algebraMap ((unionMap δ.algebraAction).algebraMap
        (tensorTrace δ.algebraAction F (MvPolynomial.X i))) =
      traceMap F p₀.sweeps (MvPolynomial.X i) := by
  erw [← place_tensorTrace _ t, ← comp_algebraMap (place _ _), place_unionMap, ← comp_algebraMap,
    pushforward_seq δ.algebraAction, handle_branch_eq h p₀]
  exact t.placement_trace i _ ⟨_root_.id, _root_.id, rfl⟩

variable (s)

include p₀ in
lemma image_denominators :
    (coefficientAction s δ h t.comparison).algebraMap ''
        ((CategoryTheory.BigradedDG.Morita.includeLeft _ _).ring ''
            (Handle.jointAction δ.algebraAction t).postDenominators) =
      (lastPageMap s e).algebraMap '' Coefficients.denominators σ := by
  have e₀ : (pushforward L.phased h.leftInclusion).algebraMap.comp
      ((unionMap δ.algebraAction).algebraMap.comp (tensorTrace δ.algebraAction F)) = traceMap F p₀.sweeps :=
    MvPolynomial.algHom_ext (map_handle_trace δ h t p₀)
  rw [JointAction.postDenominators, p₀.denominators_eq, ← e₀]
  simp only [Set.image_image]
  apply Set.image_congr
  intro x _
  erw [← ofMorphism_algebraMap, ← ofMorphism_algebraMap, ← comp_algebraMap, ← comp_algebraMap,
      restrict_handle, comp_algebraMap, comp_algebraMap]
  rfl

variable {s}

abbrev cableFactors (R : PhasedCategories) :=
  VacuumData.ofFamily R .lifted (fun _ : Fin 2 => slotCylinder)

abbrev cableSlots := ChamberFamily.ofFamily (fun _ : Fin 2 => slotCylinder)

variable (s)

def jointPlacement (tack : Placement Coefficients.cableSlots (.one T)) :=
  (Handle.jointPlacement.pair tack).seq (h.composite s.sewing.gluing)

def jointAction (tack : Placement Coefficients.cableSlots (.one T)) :=
  δ.algebraAction.mapAlgebra (chamberProduct L.phased AnnularWords.models)
    (.one L.phased .lifted (barBoundary r)) (Coefficients.jointPlacement s h tack)

def cableAction (tack : Placement Coefficients.cableSlots (.one T)) :=
  δ.algebraAction.mapAlgebra (cableFactors L.phased) (.one L.phased .lifted T) tack

lemma jointAction_eq (o : ReflectionNaturality L.phased) (tack : Placement Coefficients.cableSlots
      (.one T)) :
    (raw δ.algebraAction).tensor (cableAction δ tack) ≫ₜ coefficientAction s δ h o =
      Coefficients.jointAction s δ h tack := by
  erw [restrict_raw_action, placementMap, cableAction, ← δ.mapAlgebra_pair,
      SplitCover.compositeAction, ← δ.algebraAction.seq]
  rfl

attribute [local irreducible] raw cableAction Coefficients.jointAction Handle.jointAction

variable {s}

include p₀ in
lemma joint_coefficients (β : Width.PageLocalization s e σ)
    (b₀ : CategoryTheory.BigradedDG.Morita.FractionCalculus)
    (tack : Placement Coefficients.cableSlots (.one T)) :
    (Coefficients.jointAction s δ h tack).pointedClass ⋈ₘ (barModuleEval β).toPointedAlgebraHom =
      externalProduct ((Handle.jointAction δ.algebraAction t).restrictedDiagonal b₀)
        ((cableAction δ tack).pointedClass ⋈ₘ regularClass (vacuumAlgebra L.phased T)) := by
  refine JointFractions.identify (X := barAlgebra L.phased r) b₀
    (Handle.jointAction δ.algebraAction t)
    (Coefficients.jointAction s δ h tack) (barModuleEval β).toPointedAlgebraHom (vacuumClass s e) (coefficientAction s δ h t.comparison)
    (cableAction δ tack) ?_ ?_ ?_
  · unfold Handle.jointAction
    exact (jointAction_eq s δ h t.comparison tack).symm
  · exact restrict_diagonal s δ h _
  · rw [image_denominators s δ h t p₀]
    exact vacuum_fractions β

include p₀ in
lemma handle_cable_comparison (β : Width.PageLocalization s e σ)
    (b₀ : CategoryTheory.BigradedDG.Morita.FractionCalculus)
    (μ : CategoryTheory.BigradedDG.Morita.AlgebraMorphism (matchingAlgebra (SlotAlgebra L.phased))
        (barAlgebra L.phased r))
    (tack : Placement Coefficients.cableSlots (.one T))
      (q : CategoryTheory.BigradedDG.Morita.PointedLeftModule (JointFractions.cableTensor E) ())
    (sq : μ.algebraClass = Coefficients.jointAction s δ h tack)
    (k : Inverts (JointFractions.cableDenominators m) ((cableAction δ tack).pointedClass ⋈ₘ
          regularClass (vacuumAlgebra L.phased T))
      ((JointFractions.localizeCable m).pointedClass ⋈ₘ q.toPointedAlgebraHom)) :
    Nonempty (CommonLocalization m.w m.t₀ (CategoryTheory.BigradedDG.Morita.tensorLeftModules
          (handleCoefficient δ.algebraAction t b₀).coeff q) μ (barModuleEval β)) := by
  rw [coefficient]
  exact JointFractions.left_pair_fractions _ _ _ _ _ _ (sq.symm ▸ joint_coefficients δ h t p₀ β b₀
      tack) k

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
set_option maxHeartbeats 30000
open OAI.Algebra.BigradedComplex Skein.EnhancedSewing Decomposition ExteriorAction Diagonal
  Skein.VacuumPlacement Incidence Collar Handle
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice
open Decomposition.Seams Decomposition.Bars Width.PageSeries Bars Function
open Sum (inl inr)

abbrev handlePages := Excision.easternProductCharts.barCharts.page.toCollaredPiece

abbrev cablePortPiece := negativePortPiece Seams.decomposition 7

abbrev cableVertex := (vertex 6).toCollaredPiece

def handlePlacement : Embedding pageUnion handlePages where
  f z := stripPlacements.componentInteriorMap (inl z.1) z.2
  preservesOrientation :=
    Charge.Handle.pageInclusions.core.positive
      (C := fun i => (pages i).body.inner.domain) (M := pageUnion.body.inner.domain)
      Charge.Handle.pageInclusions.pos (fun i => stripPlacements.pos (inl i))
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain rfl := Sum.inl.inj (stripPlacements.core.tag h)
    exact congrArg _ (stripPlacements.core.inj (inl i) h)

open Bars.Pairing

lemma forward_bij : Bijective cableIdentification.inside :=
  cableEquiv.preservesCollar.exists_innerDiffeo.choose.bijective

def inverseCableMap : Embedding cablePortPiece cableVertex :=
  let short := (Equiv.ofBijective _ forward_bij).symm
  ⟨short, cableIdentification_negative.inverse short.right_inv forward_bij.surjective,
      short.injective⟩

lemma inverseCableMap_apply (x : Coefficients.cableVertex.inside.X) :
    inverseCableMap.f (cableIdentification.inside x) = x :=
  (Equiv.ofBijective _ forward_bij).left_inv x

lemma cable_label_eq : ∀ j, rightCableLeg j = Collar.cableSlots j := by decide

lemma inverseCableMap_cuff (j : Fin 2) (y) (u : OpenUnit) :
    inverseCableMap.f (cablePortPiece.body.innerCollar
      ((boundaryCharts 7).chart (Collar.cableSlots j) ((matchPath (cableMatch j)).turn.act y), u)) =
    Coefficients.cableVertex.body.innerCollar ((boundaryCharts 6).chart (leftCableLeg j) y, u) := by
  have h (x : Coefficients.cableVertex.bd.X) :
      inverseCableMap.f (cablePortPiece.body.innerCollar (cableEquiv.boundaryEquiv x, u)) =
        Coefficients.cableVertex.body.innerCollar (x, u) :=
    (congrArg inverseCableMap.f (cableIdentification.map_innerCollar x u).symm).trans (inverseCableMap_apply _)
  rw [← cable_label_eq, ← cable_angle, h]

def cablePlacement : Embedding cablePortPiece handlePages :=
  inverseCableMap.comp (restrictPage stripPlacements (inr ()))

def splitPlacement : BinaryPlacement pageUnion cablePortPiece handlePages :=
  ⟨handlePlacement, cablePlacement, Set.disjoint_left.mpr (by
    rintro _ ⟨⟨i, x⟩, rfl⟩ ⟨y, h⟩
    exact Sum.inr_ne_inl (stripPlacements.core.tag h))⟩

def pageCover : SplitCover pageUnion cablePortPiece handlePages where
  placement := splitPlacement
  cover := by
    rintro ⟨⟨⟩, y⟩
    obtain ⟨(i|⟨⟩),x,rfl⟩ := stripPlacements.core.cover y
    · exact ⟨⟨.inl (), ⟨i, x⟩⟩, rfl⟩
    · obtain ⟨z, rfl⟩ : ∃ z, inverseCableMap.f z = x := ⟨_, inverseCableMap_apply x⟩
      exact ⟨⟨.inr (), z⟩, rfl⟩

variable {X : TangleCategories} {L : PhaseLift X} (F : SweepHypotheses L)

abbrev pageRows : Width.PageRows L.phased Excision.easternProductCharts :=
  Width.PageSeries.pageRows stripPlacements F

def traceCompatibility : TraceCompatibility F (Coefficients.pageRows F) pageCover where
  sweeps := disjointPageFamily stripPlacements
  denominators_eq := trace_denominators F (disjointPageFamily stripPlacements)
  placement_eq _ := rfl

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

/-! Exact height matching. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
set_option maxHeartbeats 30000
open OAI.Algebra.BigradedComplex Skein.EnhancedSewing Decomposition ExteriorAction Diagonal
  Skein.VacuumPlacement Incidence Collar Handle
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice
open Decomposition.Seams Decomposition.Bars Width.PageSeries Bars Function
open Sum (inl inr)

open Polygon
open Sweep (Loop BoundaryLoop)

local instance : DecidableEq Loop :=
  fun i j => by cases i <;> cases j <;> first | exact .isTrue rfl | exact .isFalse (by intro; contradiction)

abbrev SlotPoint := slotCylinder.inside.X

abbrev HandlePoint := (barBoundary heightSplitting).inside.X

def matchPoint (i : factors) (x : SlotPoint) : HandlePoint :=
  heightSplitting.matchToBar (matchBoundary.interiorInclusion ((matchPlacement i).f x))

def boundaryPoint (t : BoundaryLoop) (x : SlotPoint) : HandlePoint :=
  if t.2 = .b then cutMap .bottom (branch t (Diagonal.reflection.f x)) else cutMap .top (branch t x)

def depth (t : TorusMatrix) (c : Excision.ChamberOverlap.IntervalRescaling) (x : SlotPoint) :
    ClosedBand :=
  ClosedBand.into (reflectedHeight t ((Polygon.pull c).f x).2)

lemma depth_eq (t c x) :
    (Coefficients.depth t c x).val = -(t.det * (c.m * x.2.val + c.b)) := by
  rw [← pull_val c x]; rfl

lemma matchPoint_line (i : factors) (c : Excision.ChamberOverlap.IntervalRescaling)
    (x : SlotPoint) :
    matchPoint i ((Polygon.pull c).f x) =
      matchInBoundary (Collar.matchIndex i) ((inverseShift i).act x.1,
          Coefficients.depth (inverseShift i) c x) := by
  rw [matchPoint, matchPlacement_chart, pull_angle]; rfl

def idScale : Excision.ChamberOverlap.IntervalRescaling := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

def halfScale : Excision.ChamberOverlap.IntervalRescaling := ⟨1/2, 0, by norm_num, by norm_num, by norm_num⟩

def collarScale : Excision.ChamberOverlap.IntervalRescaling := ⟨1/128, 1/128, by norm_num, by norm_num, by norm_num⟩

def innerScale : Excision.ChamberOverlap.IntervalRescaling := ⟨1/64, 1/64-1, by norm_num, by norm_num, by norm_num⟩

def matchScale (l : Loop) : Excision.ChamberOverlap.IntervalRescaling := if l = .d then collarScale else idScale

def handleScale (l : Loop) : Excision.ChamberOverlap.IntervalRescaling := if l = .d then innerScale else halfScale

abbrev handleIndex (i : HandleIndex) (a : HandleMatchIndex) := finProdFinEquiv (i, a)

lemma turn_handleIndex (i a) :
    inverseShift (.inl (Coefficients.handleIndex i a)) = (matchMatrix i a)⁻¹ := by
  simp [inverseShift, Coefficients.handleIndex]

lemma slot_handleIndex (i a) : Handle.matchIndex (Coefficients.handleIndex i a) = (i, order a) := by
  simp [Handle.matchIndex, Coefficients.handleIndex]

private lemma sign :
    ∀ i : HandleIndex, ((matchMatrix i 0)⁻¹).det = 1 ∧
    ((matchMatrix i 1)⁻¹).det = -1 ∧ ((matchMatrix i 2)⁻¹).det = 1 := by decide

private lemma next_a (i) (x : SlotPoint) :
    matchInBoundary (selfMatch i false) (((matchMatrix i 0)⁻¹).act x.1,
        Coefficients.depth (matchMatrix i 0)⁻¹ idScale x) =
      boundaryPoint (i, .a) ((Polygon.pull halfScale).f x) := by
  erw [selfMatch_eq _ _ _ _ ((Polygon.pull halfScale).f x).2, show endMatchIndex false = 0 from rfl,
    TorusMatrix.act_inv]
  · rfl
  · rw [pull_val, depth_eq, (Coefficients.sign i).1]
    push_cast
    dsimp [halfScale, idScale]; ring

private lemma next_b (i) (x : SlotPoint) :
    matchInBoundary (selfMatch i true) (((matchMatrix i 1)⁻¹).act x.1,
        Coefficients.depth (matchMatrix i 1)⁻¹ idScale x) =
      boundaryPoint (i, .b) ((Polygon.pull halfScale).f x) := by
  erw [selfMatch_eq _ _ _ _ (reverseBand ((Polygon.pull halfScale).f x).2),
      show endMatchIndex true = 1 from rfl,
    TorusMatrix.act_inv]
  · rfl
  · change 2 * -((Polygon.pull halfScale).f x).2.val = _
    rw [pull_val, depth_eq, (Coefficients.sign i).2.1]
    push_cast
    dsimp [halfScale, idScale]; ring

private def collarHeight (w : Band) : OpenUnit :=
  ⟨(w.val + 1)/128, by constructor <;> linarith [w.prop.left, w.prop.right]⟩

private lemma parameterEq_collarHeight (w : Band) (d : ClosedBand) (e : (collarHeight w).val = -d.val) :
    Width.PageSeries.ParameterEq d (collarHeight w) :=
  parameterEq_small _ _ (by unfold collarHeight; dsimp; linarith [w.prop.right]) e

private lemma next_d (i) (x : SlotPoint) :
    matchInBoundary (peripheralMatch i) (((matchMatrix i 2)⁻¹).act x.1,
        Coefficients.depth (matchMatrix i 2)⁻¹ collarScale x) =
      boundaryPoint (i, .d) ((Polygon.pull innerScale).f x) := by
  have k : slotDepth (collarHeight x.2) = ((Polygon.pull innerScale).f x).2 := by
    apply Subtype.ext
    rw [pull_val]; dsimp [slotDepth, collarHeight, innerScale]; ring
  erw [perimeter_eq _ _ _ (collarHeight x.2), TorusMatrix.act_inv, k]
  · rfl
  · refine parameterEq_collarHeight _ _ ?_
    rw [depth_eq, (Coefficients.sign i).2.2]
    push_cast
    dsimp [collarScale, collarHeight]; ring

lemma matchPoint_eq_handle (k : Fin 9) (x : SlotPoint) :
    matchPoint (.inl k) ((Polygon.pull (matchScale (Handle.matchIndex k).2)).f x) =
      boundaryPoint (Handle.matchIndex k) ((Polygon.pull (handleScale (Handle.matchIndex k).2)).f
          x) := by
  obtain ⟨⟨i, a⟩, rfl⟩ :
      ∃ p : HandleIndex × HandleMatchIndex, Coefficients.handleIndex p.1 p.2 = k :=
    (finProdFinEquiv : HandleIndex × HandleMatchIndex ≃ Fin 9).surjective k
  rw [matchPoint_line, turn_handleIndex, slot_handleIndex]
  fin_cases a
  · exact next_a i x
  · exact next_b i x
  · exact next_d i x

def cableMatchScale : Excision.ChamberOverlap.IntervalRescaling := ⟨1/128, -1/128, by norm_num, by norm_num, by norm_num⟩

def cableHandleScale : Excision.ChamberOverlap.IntervalRescaling := ⟨1/32, 1-1/32, by norm_num, by norm_num, by norm_num⟩

def CableChart (t : Placement Coefficients.cableSlots (.one cablePortPiece)) :=
  ∀ (j : Fin 2) (x : SlotPoint) (u : OpenUnit), u.val = (1 - x.2.val)/4 →
    (t.place j).f x = cablePortPiece.body.innerCollar ((boundaryCharts 7).chart
        (Collar.cableSlots j) x.1, u)

private lemma cable_turn_det :
    ∀ j : Fin 2, (inverseShift (.inr j)).det = -1 := by decide

lemma matchPoint_eq_cable (j : Fin 2) (x : SlotPoint) (t : Placement Coefficients.cableSlots
      (.one cablePortPiece)) (b : CableChart t) :
    matchPoint (.inr j) ((Polygon.pull cableMatchScale).f x) =
    cutMap .top (cablePlacement.f ((t.place j).f ((Polygon.pull cableHandleScale).f x))) := by
  let i : factors := .inr j
  let y := (inverseShift i).act x.1
  let u := collarHeight (reverseBand x.2)
  have h :
      Width.PageSeries.ParameterEq (Coefficients.depth (inverseShift i) cableMatchScale x) u := by
    refine parameterEq_collarHeight _ _ ?_
    rw [depth_eq, show (inverseShift i).det = -1 from cable_turn_det j]
    push_cast
    change (-x.2.val + 1) / 128 = _
    dsimp [cableMatchScale]; ring
  have k : u.val = (1 - ((Polygon.pull cableHandleScale).f x).2.val) / 4 := by
    rw [pull_val]
    change (-x.2.val + 1) / 128 = _
    dsimp [cableHandleScale]; ring

  have pass : ((Polygon.pull cableHandleScale).f x).1 = (matchPath (cableMatch j)).turn.act y :=
    (TorusMatrix.act_inv _ _).symm
  rw [matchPoint_line, b j _ u k, pass]
  change matchInBoundary (cableMatch j) (y, Coefficients.depth (inverseShift i) cableMatchScale x) =
    cutMap .top (stripPlacements.componentInteriorMap (inr ()) (inverseCableMap.f _))
  rw [cord_eq _ _ _ u h, inverseCableMap_cuff]
  rfl

variable {X : TangleCategories} {L : PhaseLift X} {K : Skein.BallOperations}
variable {Q : FilmEvaluation K L.phased} (s : Detection.SewnEvaluation Q)

lemma jointPlacement_handle (t : Placement Coefficients.cableSlots (.one cablePortPiece)) (k : Fin 9)
    (x : SlotPoint) :
    ((Coefficients.jointPlacement (e := Excision.easternProductCharts) s pageCover t).place
        (.inl k)).f x = boundaryPoint (Handle.matchIndex k) x := by
  let e := pageCover.composite (e := Excision.easternProductCharts) s.sewing.gluing
  change (e.place (.inl (pageInclusionLeg k).i)).f ((pageInclusionLeg k).place.f x) = _
  rw [pageInclusionLeg, boundaryPoint]
  by_cases h : k.val % 3 = 1
  · rw [ite_eq_left h, ite_eq_left ((matchIndex_b k).mpr h)]; rfl
  · rw [ite_eq_right h, ite_eq_right ((matchIndex_b k).not.mpr h)]; rfl

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
set_option maxHeartbeats 30000
open OAI.Algebra.BigradedComplex Skein.EnhancedSewing Decomposition ExteriorAction Diagonal
  Skein.VacuumPlacement Handle Polygon OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
variable {X : TangleCategories} {L : PhaseLift X} {K : Skein.BallOperations}
variable {Q : FilmEvaluation K L.phased} (s : Detection.SewnEvaluation Q)

abbrev pagePlacement (t : Placement cableSlots (.one cablePortPiece)) :=
  Coefficients.jointPlacement (e := Excision.easternProductCharts) s pageCover t

def matchInclusion : Embedding matchBoundary (barBoundary heightSplitting) :=
  (s.polygonGluing heightSplitting).left.right

def boundaryPlacement := combinedCover.seq (.one _ _ (Coefficients.matchInclusion s))

lemma matchInclusion_apply (i) (x : SlotPoint) :
    (Coefficients.matchInclusion s).f ((matchPlacement i).f x) = matchPoint i x := by
  rw [Coefficients.matchInclusion, (s.polygonGluing heightSplitting).left.viaRight,
      (s.polygonGluing heightSplitting).read_left.2]
  rfl

def rescaleBoth (a : Fin 9 → Excision.ChamberOverlap.IntervalRescaling)
    (b : Excision.ChamberOverlap.IntervalRescaling) :=
  (rescale a).pair (rescale (fun _ : Fin 2 => b))

def rescaleBoundary := rescaleBoth (fun i => matchScale (matchIndex i).2) cableMatchScale

def rescalePage := rescaleBoth (fun i => handleScale (matchIndex i).2) cableHandleScale

lemma rescaled_placements_eq (t : Placement cableSlots (.one cablePortPiece)) (b : CableChart t) :
    rescaleBoundary.seq (boundaryPlacement s) = rescalePage.seq (pagePlacement s t) := by
  apply pose_eq
  rintro (i|j) x
  · exact ((matchInclusion_apply s (.inl i) _).trans (matchPoint_eq_handle i x)).trans
      (jointPlacement_handle s t i _).symm
  · exact (matchInclusion_apply s (.inr j) _).trans (matchPoint_eq_cable j x t b)

variable (δ : CategoryAction L.phased .lifted)

abbrev placementAction (v : Placement MatchPair (.one (barBoundary heightSplitting))) :=
  δ.algebraAction.mapAlgebra (chamberProduct L.phased AnnularWords.models)
    (.one L.phased .lifted (barBoundary heightSplitting)) v

private lemma rescale_eq_id {n : ℕ} (a : Fin n → Excision.ChamberOverlap.IntervalRescaling) :
    δ.algebraAction.mapAlgebra (torusFactors L.phased (Fin n)) (torusFactors L.phased (Fin n))
      (rescale a) = CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.id _ := by
  erw [← δ.algebraAction.isotopic _ _ _ _ (rescale_sway a), δ.algebraAction.ident]

private lemma rescaleBoth_eq_id (a : Fin 9 → Excision.ChamberOverlap.IntervalRescaling)
    (b : Excision.ChamberOverlap.IntervalRescaling) :
    δ.algebraAction.mapAlgebra (chamberProduct L.phased AnnularWords.models)
      (chamberProduct L.phased AnnularWords.models) (rescaleBoth a b) = CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.id _ := by
  erw [rescaleBoth, δ.mapAlgebra_pair (torusFactors L.phased (Fin 9))
      (torusFactors L.phased (Fin 2))
    (torusFactors L.phased (Fin 9)) (torusFactors L.phased (Fin 2)), rescale_eq_id, rescale_eq_id, tensor_id]
  rfl

private lemma rescale_action (a : Fin 9 → Excision.ChamberOverlap.IntervalRescaling)
    (b : Excision.ChamberOverlap.IntervalRescaling) (v : Placement MatchPair
      (.one (barBoundary heightSplitting))) :
    placementAction δ ((rescaleBoth a b).seq v) = placementAction δ v := by
  erw [placementAction, δ.algebraAction.seq _ (chamberProduct L.phased AnnularWords.models),
      rescaleBoth_eq_id, id_comp]

lemma placement_actions_eq (t : Placement cableSlots (.one cablePortPiece)) (b : CableChart t) :
    placementAction δ (boundaryPlacement s) = placementAction δ (pagePlacement s t) := by
  have h := congrArg (placementAction δ) (rescaled_placements_eq s t b)
  rwa [rescaleBoundary, rescalePage, rescale_action, rescale_action] at h

lemma jointAction_eq_matches (t : Placement cableSlots (.one cablePortPiece)) (b : CableChart t) :
    ((matchData δ).μ.compose (matchToBar s heightSplitting)).algebraClass =
      Coefficients.jointAction (e := Excision.easternProductCharts) s δ pageCover t := by
  erw [ofMorphism_comp, matchMap_eq_boundary, matchToBar, right_foot _ _ δ.algebraAction,
      pushforward_one δ.algebraAction, matchAction,
    ← δ.algebraAction.seq]
  exact placement_actions_eq s δ t b

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
set_option maxHeartbeats 30000
open OAI.Algebra.BigradedComplex Skein.EnhancedSewing Decomposition ExteriorAction Diagonal
  Skein.VacuumPlacement Handle Polygon Collar Width.PageSeries
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.BigradedDG.Morita.Pointed
open scoped OAI.CategoryTheory
open Manifold.Gluing

variable {X : TangleCategories} {L : PhaseLift X} (δ : CategoryAction L.phased .lifted)
variable {K : Skein.BallOperations} {Q : FilmEvaluation K L.phased} {s : Detection.SewnEvaluation Q}
variable {F : SweepHypotheses L} (β : Width.PageLocalization s Excision.easternProductCharts
    (Coefficients.pageRows F))
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {r : CylinderOps}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (SlotAlgebra L.phased) ()}
variable (f : CollarData H r pin Seams.decomposition)

lemma cable_chart : CableChart (Cable.cablePlacement f) := by
  intro j x u h
  obtain ⟨w, k, y⟩ := (f.v 7).chart (Collar.cableSlots j) x.1 x.2
  obtain rfl : w = toHalf u := Subtype.ext (k.trans h.symm)
  apply cablePortPiece.body.inner.open_emb.injective
  rw [cablePortPiece.body.map_innerCollar]
  exact y

private lemma diagonal_eq (A : CategoryTheory.BigradedDG.Morita.DGAlgebra) :
    (regularClass A).asMarkedClass = (alg A).basepointEvaluation := by
  rw [← identityLeft_eq_regularClass, MarkedClass.asMarkedClass_markedClass, (alg A).basepointEvaluation_eq]
  rfl

variable (c : CentralParameter f.annular) (b : CategoryTheory.BigradedDG.Morita.FractionCalculus)
  (m : CableEvaluation.CableLocalization f)

attribute [local irreducible] MarkedClass.asMarkedClass MarkedClass.compose regularClass cableAction

lemma cable_fractions :
    Inverts (JointFractions.cableDenominators (localization f.annular c))
      ((cableAction δ (Cable.cablePlacement f)).pointedClass ⋈ₘ regularClass
          (vacuumAlgebra L.phased cablePortPiece))
      ((JointFractions.localizeCable (localization f.annular c)).pointedClass ⋈ₘ
          (Cable.cableAction f δ.algebraAction c b m).coeff.toPointedAlgebraHom) := by
  unfold JointFractions.localizeCable
  unfold Diagonal.Inverts LocalizationRelation
  erw [MarkedClass.asMarkedClass_compose,
      MarkedClass.asMarkedClass_compose, MarkedClass.asMarkedClass_quasiFunctorClass, diagonal_eq,
    MarkedClass.asMarkedClass_quasiFunctorClass, MarkedClass.asMarkedClass_markedClass, asPointedFunctor_ofMorphism]
  unfold cableAction
  exact Cable.left_fractions f δ.algebraAction c b m

variable (t : SweepData F (localization f.annular c)) (h : Invariant (localization f.annular c))

abbrev handleCoefficients : HandleCoefficients f Decomposition.Bars.decomposition :=
  transportCoefficient f.annular δ.algebraAction c t b

abbrev cableCoefficient := Cable.cableAction f δ.algebraAction c b m

abbrev polygonAction := matchingAction δ.algebraAction f.annular c h b

lemma handle_comparison :
    Nonempty (CommonLocalization (f.annular.slot.endMap emptyTangle) (pinEvaluation f)
      (pageCoefficient (handleCoefficients δ f c b t) (cableCoefficient δ f c b m))
      ((matchData δ).μ.compose (matchToBar s heightSplitting)) (barModuleEval β)) :=
  handle_cable_comparison (e := Excision.easternProductCharts) δ pageCover t
    (traceCompatibility F) β b
    _ (Cable.cablePlacement f) (cableCoefficient δ f c b m).coeff (jointAction_eq_matches s δ _
        (cable_chart f)) (cable_fractions ..)

variable (o : ReflectionLaws L.phased)

lemma polygon_comparison :
    DiagonalCompatibility (f.annular.slot.endMap emptyTangle) (pinEvaluation f)
      (polygonAction δ f c b h) ((negativeMatchMap o (matchData δ)).compose
          (matchToCap s heightSplitting))
      (tLocalizedPairing s slotDiagram) (capEval s Excision.easternProductCharts) :=
  ExteriorSquare.matching_compatible (d := ofPlacements δ.algebraAction h)
    (neg := negativeMatchMap o (matchData δ)) b (exteriorSquare δ s o)

def coefficients :
    MatchComparison β slotDiagram (handleCoefficients δ f c b t) (cableCoefficient δ f c b m)
      (polygonAction δ f c b h) where
  meet := matchData δ
  μNeg := negativeMatchMap o (matchData δ)
  compat := negativeMatchMap_compat o (matchData δ)
  compatible := polygon_comparison δ f c b h o
  localization := (handle_comparison δ β f c b m t).some

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

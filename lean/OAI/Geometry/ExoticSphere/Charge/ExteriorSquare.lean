import OAI.Geometry.ExoticSphere.Charge.MatchingCoefficients
import OAI.Geometry.ExoticSphere.Charge.PolygonCoordinates
import OAI.Geometry.ExoticSphere.Charge.Reflections
import OAI.Geometry.ExoticSphere.Charge.VacuumDiagonal
import OAI.Geometry.ExoticSphere.Excision.EasternProductCharts

/-!
The simultaneous placement of matching and collar coordinates identifies the two maps in the
exterior sewing square.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Decomposition
  ExteriorAction Diagonal Polygon OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
set_option genInjectivity false
set_option maxHeartbeats 15000
open OAI.CategoryTheory.DG.DerivedBimodule AnnularWords Incidence Sweep Collar

variable {m : Models} {r : HeightSplitting} {P : SeamDecomposition r} {R : PhasedCategories}
variable {K : Skein.BallOperations} {Q : FilmEvaluation K R}
variable {b : BarDecomposition P} {c : CapDecomposition b}
variable (s : Detection.SewnEvaluation Q) (e : EastCharts c) (v : SlotEmbedding m P)

abbrev exteriorAction (r : HeightSplitting) :
    Morita.AlgebraMorphismClass (vacuumAlgebra R (matchChamber r).neg ▪ slotAlgebra R r)
      (capAlgebra R r) :=
  (vacuumFoot s.sewing.gluing R (s.polygonGluing r).right).algebraClass

structure ExteriorSquare (orbit : Morita.AlgebraMorphismClass ((matchingAlgebra (vacuumEnd m R)) ▪
        (slotTensor (vacuumEnd m R))) (Morita.tensorPower (vacuumEnd m R) Incidence.Cap))
    (neg : Morita.AlgebraMorphismClass (matchingAlgebra (vacuumEnd m R)).op
        (vacuumAlgebra R (matchChamber r).neg)) where
  slotMap : Morita.AlgebraMorphismClass (slotTensor (vacuumEnd m R)) (slotAlgebra R r).op
  iso : slotMap.IsIso
  branches (a) : (Morita.includePowerFactor _ a).algebraClass ≫ₜ slotMap = (v.τ R a).algebraClass
  opSlotMap : Morita.AlgebraMorphismClass (slotTensor (vacuumEnd m R)).op (slotAlgebra R r)
  opSlot_eq : slotMap.opposite = opSlotMap ≫ₜ doubleOp _
  capMap : Morita.AlgebraMorphismClass (Morita.tensorPower (vacuumEnd m R) Incidence.Cap).op (capAlgebra R r)
  restrict_vacuum : capMap.pointedClass ⋈ₘ (capEval s e).toPointedAlgebraHom = regularClass (Morita.tensorPower (vacuumEnd m R) Incidence.Cap).op
  joint :
    neg.tensor opSlotMap ≫ₜ exteriorAction s r =
      opTensorMap (matchingAlgebra (vacuumEnd m R)) (slotTensor (vacuumEnd m R)) ≫ₜ orbit.opposite ≫ₜ capMap

variable {s e v} {B : Morita.DGAlgebra} {mtr : ParameterLocalization (vacuumEnd m R) B}
  {d : JointAction mtr}
variable {neg : Morita.AlgebraMorphism (matchingAlgebra (vacuumEnd m R)).op
    (vacuumAlgebra R (matchChamber r).neg)}
variable (x : ExteriorSquare s e v d.jointMap neg.algebraClass)

attribute [local irreducible] capEval Morita.AlgebraMorphismClass.tensor

namespace ExteriorSquare

lemma restrict_matches :
    (neg.compose (matchToCap s r)).algebraClass = d.raw.opposite ≫ₜ x.capMap := by
  rw [ofMorphism_comp, matchToCap, firstFoot, ofMorphism_comp, JointAction.raw, opposite_comp,
      ← firstFactor_opTensorMap, assoc, assoc,
    ← x.joint, ← assoc (g := neg.algebraClass.tensor x.opSlotMap), first_tensor, assoc]
  rfl

lemma restrict_slot (a : Slot) :
    (Morita.includePowerFactor (vacuumEnd m R) a).algebraClass.opposite ≫ₜ x.opSlotMap ≫ₜ
      (slotsToCap s r).algebraClass =
      (d.slot a).opposite ≫ₜ x.capMap := by
  rw [slotsToCap, lastFoot, ofMorphism_comp, JointAction.slot, opposite_comp, opposite_comp,
      ← lastFactor_opTensorMap]
  simp only [assoc]
  rw [← x.joint, ← assoc (g := neg.algebraClass.tensor x.opSlotMap), last_tensor, assoc]
  rfl

lemma reveal_slot (y : (slotTensor (vacuumEnd m R)).cohomHom () ()) :
    x.opSlotMap.onCohomology (Morita.opposite (slotTensor (vacuumEnd m R)) y) =
      x.slotMap.onCohomology y := by
  have k := opposite_onCohomology x.slotMap y
  rw [x.opSlot_eq, comp_onCohomology, doubleOp_h] at k
  exact k

lemma slot_trace (a : Slot) (y : (vacuumEnd m R).cohomHom () ()) :
    tLocalizedPairing s v a y = x.capMap.onCohomology (Morita.opposite
        (Morita.tensorPower (vacuumEnd m R) Incidence.Cap) ((d.slot a).onCohomology y)) := by
  rw [← opposite_onCohomology, ← comp_onCohomology, ← x.restrict_slot, comp_onCohomology,
      comp_onCohomology, opposite_onCohomology,
    x.reveal_slot, ← comp_onCohomology, x.branches, ofMorphism_onCohomology, ofMorphism_onCohomology]
  rfl

lemma matching_compatible (guide : Morita.FractionCalculus)
    (x : ExteriorSquare s e v d.jointMap neg.algebraClass) :
    DiagonalCompatibility mtr.w mtr.t₀ (d.matchingAction guide) (neg.compose (matchToCap s r))
      (tLocalizedPairing s v) (capEval s e) :=
  diagonalCompatibility _ _ _ _ _ _ _ _ (d.match_square guide) d.map_match_trace x.restrict_matches
    x.restrict_vacuum _ (d.slot_square guide) x.slot_trace

end ExteriorSquare

variable (o : ReflectionLaws R) (mood : ChamberEquivalence R m r)

/-- Negative match placement. Use adjoint-to-opposite of positive. -/
def negativeMatchMap :
    Morita.AlgebraMorphism (matchingAlgebra (vacuumEnd m R)).op
      (vacuumAlgebra R (matchChamber r).neg) :=
  (mood.μ.algebraClass.opposite ≫ₜ (o.toReflectionNaturality.iso
        (matchChamber r)).inv).representative

attribute [local irreducible] oppositeIdentification Coefficients.reflection ChamberEquivalence.μ

lemma negativeMatchMap_comp :
    (negativeMatchMap o mood).algebraClass ≫ₜ oppositeIdentification R (matchChamber r) =
      mood.μ.algebraClass.opposite := by
  rw [negativeMatchMap, ofMorphism_representative, assoc, (o.toReflectionNaturality.iso _).right,
      comp_id]

lemma negativeMatchMap_compat :
    ∃ k : Morita.RightAdjoint mood.μ, Nonempty (Morita.PointedEquivalence
        (((negativeMatchMap o mood).compose (invVac R (matchChamber r))).pointedBimodule)
        k.pointedBimodule.op) := by
  use mood.μ.rightAdjointData
  have e :
      ((negativeMatchMap o mood).compose (invVac R (matchChamber r))).algebraClass =
        mood.μ.rightAdjointData.opposite.algebraClass := by
    rw [ofMorphism_comp, ← opposite_ofMorphism, ← negativeMatchMap_comp o mood]
    unfold oppositeIdentification; rfl
  obtain ⟨h⟩ := ofMorphism_eq.mp e
  exact ⟨h.pointedBimodule ()⟩

variable (s)

def exteriorPlacement (r : HeightSplitting) :
    BinaryPlacement (matchChamber r) (slotChamber r).neg (capBoundary r).neg :=
  complement (M := matchChamber r) (opening s.sewing.gluing (s.polygonGluing r).right)

variable (e v)

structure PlacementSquare (orbit : Morita.AlgebraMorphismClass ((matchingAlgebra (vacuumEnd m R)) ▪
        (slotTensor (vacuumEnd m R))) (Morita.tensorPower (vacuumEnd m R) Incidence.Cap)) where
  slotMap : Morita.AlgebraMorphismClass (slotTensor (vacuumEnd m R)) (vacuumAlgebra R (slotChamber r).neg)
  slot_iso : slotMap.IsIso
  paths (a) : (Morita.includePowerFactor _ a).algebraClass ≫ₜ slotMap = pushforward R (v.site a)
  capMap : Morita.AlgebraMorphismClass (Morita.tensorPower (vacuumEnd m R) Incidence.Cap) (vacuumAlgebra R e.capCharts.page.toCollaredPiece.neg)
  cap_iso : capMap.IsIso
  square_eq :
    mood.μ.algebraClass.tensor slotMap ≫ₜ binaryMap R (exteriorPlacement s r) =
      orbit ≫ₜ capMap ≫ₜ
        pushforward (A := e.capCharts.page.toCollaredPiece.neg) (B := (capBoundary r).neg) R e.capCharts.cut.right.neg

variable {s e v mood}
namespace PlacementSquare
variable {orbit : Morita.AlgebraMorphismClass ((matchingAlgebra (vacuumEnd m R)) ▪
      (slotTensor (vacuumEnd m R))) (Morita.tensorPower (vacuumEnd m R) Incidence.Cap)}
  (a : PlacementSquare s e v mood orbit)
variable (S : Skein.VacuumPlacement.AlgebraAction R .lifted)

def reflectedCaps :
    Morita.AlgebraMorphismClass (Morita.tensorPower (vacuumEnd m R) Incidence.Cap).op
      (capAlgebra R r) :=
  a.capMap.opposite ≫ₜ (o.reflection_iso _).inv ≫ₜ
    pushforward (A := e.capCharts.page.toCollaredPiece) (B := capBoundary r) R e.capCharts.cut.right

def reflectedSlots :
    Morita.AlgebraMorphismClass (slotTensor (vacuumEnd m R)).op (slotAlgebra R r) :=
  a.slotMap.opposite ≫ₜ (o.reflection_iso _).inv

lemma reflectedCaps_comp :
    a.reflectedCaps o ≫ₜ Coefficients.reflection R (capBoundary r) =
      (a.capMap ≫ₜ pushforward (A := e.capCharts.page.toCollaredPiece.neg)
          (B := (capBoundary r).neg) R e.capCharts.cut.right.neg).opposite := by
  rw [reflectedCaps, assoc, assoc, o.unary_compat,
      ← assoc (g := Coefficients.reflection R e.capCharts.page.toCollaredPiece),
    (o.reflection_iso _).right, id_comp, opposite_comp]

lemma reflectedSlots_comp :
    a.reflectedSlots o ≫ₜ Coefficients.reflection R (slotChamber r) = a.slotMap.opposite := by
  rw [reflectedSlots, assoc, (o.reflection_iso _).right, comp_id]

lemma reflected_square :
    (negativeMatchMap o mood).algebraClass.tensor (a.reflectedSlots o) ≫ₜ exteriorAction s r =
      opTensorMap (matchingAlgebra (vacuumEnd m R)) (slotTensor (vacuumEnd m R)) ≫ₜ
        orbit.opposite ≫ₜ a.reflectedCaps o := by
  have k : exteriorAction s r ≫ₜ Coefficients.reflection R (capBoundary r) =
      (oppositeIdentification R (matchChamber r)).tensor (Coefficients.reflection R (slotChamber r)) ≫ₜ
      opTensorMap _ _ ≫ₜ (binaryMap R (exteriorPlacement s r)).opposite := by
    rw [exteriorAction, foot]
    exact o.complementary (M := matchChamber r) (opening s.sewing.gluing (s.polygonGluing r).right)
  apply (o.reflection_iso (capBoundary r)).cancel_right
  rw [assoc, assoc, assoc, k,
    ← assoc, ← tensor_comp, negativeMatchMap_comp, reflectedSlots_comp,
    ← assoc, opTensorMap_natural, assoc, ← opposite_comp, a.square_eq, opposite_comp, a.reflectedCaps_comp]

include S in
lemma restrict_vacuum :
    (a.reflectedCaps o).pointedClass ⋈ₘ (capEval s e).toPointedAlgebraHom =
      regularClass (Morita.tensorPower (vacuumEnd m R) Incidence.Cap).op := by
  have k :
      (pushforward (A := e.capCharts.page.toCollaredPiece) (B := capBoundary r) R
          e.capCharts.cut.right).pointedClass ⋈ₘ
      (capEval s e).toPointedAlgebraHom = regularClass _ := by
    rw [← right_foot s.sewing.gluing e.capCharts.cut S]
    unfold capEval
    exact wall_top (s.cap e)
  rw [reflectedCaps, pointedClass_comp, pointedClass_comp, MarkedClass.assoc, MarkedClass.assoc, k,
      regularClass_iso (o.reflection_iso _).inv_isIso,
    regularClass_iso a.cap_iso.opposite_isIso]

def exteriorSquare : ExteriorSquare s e v orbit (negativeMatchMap o mood).algebraClass where
  slotMap := a.slotMap ≫ₜ oppositeIdentification R (slotChamber r)
  iso := a.slot_iso.comp (o.toReflectionNaturality.iso _)
  branches i := by
    rw [← assoc, a.paths, SlotEmbedding.τ, ofMorphism_comp]
    unfold oppositeIdentification; rfl
  opSlotMap := a.reflectedSlots o
  opSlot_eq := by
    rw [opposite_comp, ← a.reflectedSlots_comp o, assoc, o.reflection_comp]
  capMap := a.reflectedCaps o
  restrict_vacuum := a.restrict_vacuum o S
  joint := a.reflected_square o

end PlacementSquare
end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
open OAI.Algebra.BigradedComplex Skein.EnhancedSewing Decomposition ExteriorAction Diagonal
  Skein.VacuumPlacement Incidence Sweep Collar
open Polygon OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass Manifold.Gluing
  Manifold.Cutting

set_option maxHeartbeats 30000

section
variable {X : ChamberFamily} {G : Manifold.Collars.CollaredPiece 2}

lemma pose_eq {p q : Placement X (.one G)} (h : ∀ i x, (p.place i).f x = (q.place i).f x) :
    p = q :=
  Placement.ext fun i => Component.ext rfl (fun x => congrArg
      (fun y => (⟨(), y⟩ : (ChamberFamily.one G).TotalSpace)) (h i x))

end

lemma collar_placements_cover : slotCover.Surjective := by
  rintro ⟨_, y⟩
  obtain ⟨z, h⟩ := Seams.slots.inside_union.surjective y
  exact ⟨z, congrArg (fun x => (⟨(), x⟩ : (ChamberFamily.one slotBoundary).TotalSpace)) h⟩

abbrev negativePages := Excision.easternProductCharts.capCharts.page.toCollaredPiece.neg

def pageInclusions :
    Manifold.Collars.CollaredDecomposition (fun j => (Caps.page j).toCollaredPiece)
      Excision.easternProductCharts.capCharts.page.toCollaredPiece :=
  Manifold.Collars.Prism.pageCollaredDecomposition Caps.decomposition.caps Caps.decomposition.prisms

def capInclusion (j : Incidence.Cap) : Embedding slotCylinder negativePages :=
  (capEmbedding j).comp ⟨pageInclusions.componentInteriorMap j, (pageInclusions.pos j).neg,
      pageInclusions.core.inj j⟩

def capPlacement : Placement (torusFamily Incidence.Cap) (.one negativePages) :=
  .many _ _ capInclusion (fun _ _ n => Set.disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact n (congrArg Sigma.fst (pageInclusions.core.union.injective
      (a₁ := ⟨_, _⟩) (a₂ := ⟨_, _⟩) e.symm))))

lemma capPlacement_cover : capPlacement.Surjective := by
  rintro ⟨⟨⟩, y⟩
  obtain ⟨j, x, rfl⟩ := pageInclusions.core.cover y
  obtain ⟨z, rfl⟩ := capEmbedding_surjective j x
  exact ⟨⟨j, z⟩, rfl⟩

abbrev exteriorInclusion : Embedding negativePages (capBoundary heightSplitting).neg :=
  Excision.easternProductCharts.capCharts.cut.right.neg

lemma far_leaf_eq_face (W : Manifold.Collars.CompactPiece 3) (t : Manifold.Collars.Prism W)
    (e : Manifold.Collars.Prism.End) (z : t.page.X)
    (h : ∀ x u, t.page.body.collar.map (x, u) = z → (1/16)*3/4 ≤ u.val) :
    t.extendedFace Manifold.Collars.Prism.Width.basic.east e z = t.face e z := by
  by_cases k : z ∈ Set.range t.page.body.collar.map
  · obtain ⟨⟨x, u⟩, rfl⟩ := k
    exact t.extendedFace_fixed _ _ x u (Manifold.Collars.Prism.Width.basic.east_outer e u
        (h x u rfl))
  exact t.extendedFace_off _ _ k

lemma top_leaf_eq_face (j : Incidence.Cap) (z) (d : ClosedBand) (h : |d.val| ≤ 15/32) :
    (Caps.prism j).extendedFace Manifold.Collars.Prism.Width.basic.east .top (z, d) =
      (Caps.prism j).top (z, d) := by
  rw [abs_le] at h
  refine far_leaf_eq_face _ (Caps.prism j) _ _ ?_
  intro x u e
  have k := congrArg Subtype.val (congrArg Prod.snd e)
  rcases x with x|x
  · change u.val - 1 = d.val at k; linarith
  · change -(u.val - 1) = d.val at k; linarith

section
variable {I : Type} [Finite I] {W : Manifold.Collars.CompactPiece 3}
  (v : Manifold.Collars.Split I W)
  (t : (i : I) → Manifold.Collars.Prism (v.part i)) (w : Manifold.Collars.Prism.Width)

lemma right_cut_eq (i) (z : (t i).page.toCollaredPiece.inside.X) :
    (Manifold.Collars.Prism.pageDecomposition v t w).cut.right.f
      ((Manifold.Collars.Prism.pageCollaredDecomposition v t).componentInteriorMap i z) =
      (v.incl i).edge ((t i).extendedFace w.east .top ((t i).page.toCollaredPiece.interiorInclusion
            z)) := by
  rw [(Manifold.Collars.Prism.pageDecomposition v t w).cut.viaRight, Function.comp_apply]
  change (Manifold.Collars.Prism.pageDecomposition v t w).cut.j
    ((Manifold.Collars.Prism.pageDecomposition v t w).page.toCollaredPiece.interiorInclusion _) = _
  erw [← (Manifold.Collars.Prism.pageCollaredDecomposition v t).interior_eq]
  exact Manifold.Collars.Prism.pageDecomposition_right v t w _ _

end

lemma composite_cap_eq (j : Incidence.Cap) (x : slotCylinder.inside.X) (h : |x.2.val| ≤ 15/32) :
    exteriorInclusion.f ((capInclusion j).f x) = capPoint j x :=
  (right_cut_eq Caps.decomposition.caps Caps.decomposition.prisms .basic j
      ((capEmbedding j).f x)).trans
    (congrArg (Caps.capEmbedding j).edge (top_leaf_eq_face j ((capCoordinates j).act x.1)
          (ClosedBand.into x.2) h))

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
  (s : Detection.SewnEvaluation Q)

lemma left_placement_eq (i : factors) (x : slotCylinder.inside.X) :
    (exteriorPlacement s heightSplitting).l.f ((matchPlacement i).f x) =
      exteriorInclusion.f ((capInclusion (Collar.capIndex i)).f
          ((matchChart i).embedding.f x)) := by
  rw [composite_cap_eq _ _ (matchChart_alignment i x).2, (matchChart_alignment i x).1]
  change (s.polygonGluing heightSplitting).right.left.f ((matchPlacement i).f x) = _
  rw [(s.polygonGluing heightSplitting).right.viaLeft,
      (s.polygonGluing heightSplitting).read_right.1]
  rfl

lemma right_placement_eq (i : Slot) (x : slotCylinder.inside.X) :
    (exteriorPlacement s heightSplitting).r.f ((slotPlacement i).f ((pull (slotScale i)).f x)) =
      exteriorInclusion.f ((capInclusion (slotCap i)).f ((slotChart i).embedding.f x)) := by
  rw [composite_cap_eq _ _ (slotChart_alignment i x).2, (slotChart_alignment i x).1]
  change (s.polygonGluing heightSplitting).right.right.f ((slotPlacement i).f
      ((pull (slotScale i)).f x)) = _
  rw [(s.polygonGluing heightSplitting).right.viaRight,
      (s.polygonGluing heightSplitting).read_right.2]
  rfl

lemma placements_commute :
    (combinedCover.pair ((rescale slotScale).seq slotCover)).seq
      (.two _ _ _ (exteriorPlacement s heightSplitting)) =
      jointPlacement.seq (capPlacement.seq (.one _ _ exteriorInclusion)) := by
  apply pose_eq
  rintro ((i|i)|i) x
  · exact left_placement_eq s (.inl i) x
  · exact left_placement_eq s (.inr i) x
  · exact right_placement_eq s i x

variable (S : AlgebraAction R .lifted)

abbrev matchAction :
    CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass (matchingAlgebra (SlotAlgebra R))
      (vacuumAlgebra R matchBoundary) :=
  S.mapAlgebra (matchFactors R) (.one R .lifted matchBoundary) combinedCover

lemma rescaled_action_eq :
    S.mapAlgebra (torusFactors R Slot) (.one R .lifted slotBoundary)
      ((rescale slotScale).seq slotCover) =
      S.mapAlgebra (torusFactors R Slot) (.one R .lifted slotBoundary) slotCover := by
  rw [S.seq (torusFactors R Slot) (torusFactors R Slot) (VacuumData.one R .lifted slotBoundary)
      (rescale slotScale) slotCover]
  erw [← S.isotopic (torusFactors R Slot) (torusFactors R Slot) _ (rescale slotScale)
      (rescale_sway slotScale),
    S.ident, id_comp]

attribute [local irreducible] ChamberEquivalence.μ pushforward Coefficients.binaryMap comp tensor

/-- Raw negative placement square. -/
def placementSquare (m : ChamberEquivalence R AnnularWords.models heightSplitting)
    (price : m.μ.algebraClass = matchAction S) :
    PlacementSquare s Excision.easternProductCharts slotDiagram m (jointMap S) where
  slotMap := S.mapAlgebra (torusFactors R Slot) (.one R .lifted slotBoundary) slotCover
  slot_iso := S.surjective (torusFactors R Slot) (.one R .lifted slotBoundary) slotCover collar_placements_cover
  paths i := inlet_comp S (fun _ : Slot => slotCylinder) slotCover i
  capMap := S.mapAlgebra (capFactors R) (.one R .lifted negativePages) capPlacement
  cap_iso := S.surjective (capFactors R) (.one R .lifted negativePages) capPlacement capPlacement_cover
  square_eq := by
    rw [price, ← rescaled_action_eq S]
    erw [matchAction, binaryMap_eq_action R S, jointMap, pushforward_one S, ← map_pair S,
      ← S.seq, ← S.seq, ← S.seq, placements_commute s]

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.MatchProjection.Coefficients
open OAI.Algebra.BigradedComplex Skein.EnhancedSewing Decomposition ExteriorAction Diagonal
  Skein.VacuumPlacement Polygon OAI.CategoryTheory.BigradedDG.Morita.Pointed

private lemma read_corner {X Y : PointedCategory} {A : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    {obj : X → Y}
    (chamber : CategoryTheory.BigradedDG.Morita.QuasiFunctor X.A Y.A obj) (h : obj X.basepoint =
        Y.basepoint) (e : A = X.basepointEnd) :
    (e.symm ▸ chamber.toEnd X.basepoint Y.basepoint h :
        CategoryTheory.BigradedDG.Morita.AlgebraMorphism A Y.basepointEnd).algebraClass =
      Read.eval e rfl (PointedFunctor.of X Y chamber h) := by
  cases e
  exact (PointedFunctor.onBasepointEnd_of ..).symm

variable {R : PhasedCategories}

def matchEquiv {m : AnnularWords.Models} {r : HeightSplitting} (d : ChamberEquivalence R m r) :
    PointedFunctor (chamberProduct R m).pointedCategory (componentData R .lifted
        (matchChamber r)) :=
  .of _ _ d.chamber d.vacuum_eq

lemma exists_match_data {m : AnnularWords.Models} {r : HeightSplitting}
    (p : PointedFunctor (chamberProduct R m).pointedCategory (componentData R .lifted
          (matchChamber r))) (s : p.IsEquivalence) :
    ∃ d, matchEquiv d = p := by
  obtain ⟨obj, chamber, h, rfl⟩ := p.exists_present
  refine ⟨⟨obj, h, chamber, (PointedFunctor.fullyFaithful_of chamber h).mp s.fullyFaithful, ?_⟩,
      rfl⟩
  exact (PointedFunctor.essentiallySurjective_of_represents _ _
      (PointedFunctor.represents_of chamber h)).mp s.essentiallySurjective

lemma matchMap_eq_read {m : AnnularWords.Models} {r : HeightSplitting}
    (d : ChamberEquivalence R m r) :
    d.μ.algebraClass = Read.read (chamberProduct R m) (.one R .lifted (matchChamber r))
      (matchEquiv d) :=
  read_corner (X := (chamberProduct R m).pointedCategory) (Y := componentData R .lifted
      (matchChamber r)) d.chamber d.vacuum_eq chamberProduct_vac

variable (C : CategoryAction R .lifted)

def coverMap :=
  C.mapPlacement (chamberProduct R AnnularWords.models) (.one R .lifted matchBoundary) combinedCover

lemma coverMap_iso : (coverMap C).IsEquivalence :=
  C.surjective (chamberProduct R AnnularWords.models) (.one R .lifted matchBoundary) combinedCover
    combinedCover_cover

def matchData : ChamberEquivalence R AnnularWords.models heightSplitting :=
  (exists_match_data (r := heightSplitting) _ (coverMap_iso C)).choose

lemma matchEquiv_eq_cover : matchEquiv (matchData C) = coverMap C :=
  (exists_match_data (r := heightSplitting) _ (coverMap_iso C)).choose_spec

lemma matchMap_eq_boundary : (matchData C).μ.algebraClass = matchAction C.algebraAction := by
  rw [matchMap_eq_read, matchEquiv_eq_cover]
  rfl

variable {K : Skein.BallOperations} {Q : FilmEvaluation K R} (s : Detection.SewnEvaluation Q)

def boundarySquare :=
  placementSquare s C.algebraAction (matchData C) (matchMap_eq_boundary C)

def exteriorSquare (o : ReflectionLaws R) :
    ExteriorSquare s Excision.easternProductCharts slotDiagram (jointMap C.algebraAction)
      (negativeMatchMap o (matchData C)).algebraClass :=
  (boundarySquare C s).exteriorSquare o C.algebraAction

end Charge.MatchProjection.Coefficients

end

end OAI.Geometry.ExoticSphere

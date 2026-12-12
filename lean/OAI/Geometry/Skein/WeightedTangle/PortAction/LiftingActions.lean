import OAI.Geometry.Skein.WeightedTangle.PortAction.EquivariantLifts

/-!
A comparison of scaled diagrams lifts a signed port action compatibly with the site functors and
reflection.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
section
open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.CategoryTheory.DG.DGCat OAI.CategoryTheory.StrictBar StrandInsertion
  OAI.Algebra.BigradedComplex
attribute [local instance] relativeDK

variable {K : ChamberFamily.{0}} {D : SmallScaleModel (ChamberFamily.inputPoints K)}
  {C : D.RealizesInsertions}

abbrev ScaledDiagrams (D : SmallScaleModel (ChamberFamily.inputPoints K)) :=
  SplitDiagram (TotalContext D.AdmissibleColor) DGCat

structure ComparisonDiagram (C : D.RealizesInsertions) (U : ScaledDiagrams D)
    (G : GlobalDiagram .bare) (F : ActionDiagrams (ChamberFamily.inputPoints K)) where
  left : U ⟶ pullbackContext D.realize G
  right : U ⟶ pullbackContext D.forgetCondition F
  clean : WeakEq left
  finiteNonzeroFibers : WeakEq right
  stepped : PrismLocal G

abbrev strandInclusion (G : GlobalDiagram .bare) (i : ScaledPrism) :=
  constantInclusion G ThroughStrand.unitBoundary.signature (unitPrism (productParameter i))

abbrev signedStrand (K : ChamberFamily.{0}) (h : Topology.Prismᵒᵖ) :=
  strandSite (ChamberFamily.inputPoints K) h

abbrev strandCategory (F : ActionDiagrams (ChamberFamily.inputPoints K)) (h : Topology.Prismᵒᵖ) :=
  strandUnitObject F (signedStrand K h) rfl

variable {U : ScaledDiagrams D} {G : GlobalDiagram .bare}
  {F : ActionDiagrams (ChamberFamily.inputPoints K)}
  (B : ComparisonDiagram C U G F) (a : StrandDot G) (i : ScaledPrism)

namespace ComparisonDiagram

abbrev strandContext (C : D.RealizesInsertions) (i : ScaledPrism) :=
  singleColor (C.admissibleStrand i)

lemma equivariantModels (G : GlobalDiagram .bare) (C : D.RealizesInsertions) (i : ScaledPrism) :
    unitObj (pullbackContext D.realize G) (C.strandUnit i) =
      (strandInclusion G i).obj ThroughStrand.verticalArc :=
  (scan_unitObj D.realize G (C.strandUnit i) rfl).trans
    ((unitObj_null G _ _ (constantArc _)).trans
      (constantInclusion_mark G ThroughStrand.unitBoundary.signature _ ThroughStrand.verticalArc).symm)

lemma eval_strandUnit (F : ActionDiagrams (ChamberFamily.inputPoints K)) (C : D.RealizesInsertions)
    (i : ScaledPrism) :
    unitObj (pullbackContext D.forgetCondition F) (C.strandUnit i) = strandCategory F i.1 :=
  scan_unitObj D.forgetCondition F (C.strandUnit i) rfl

lemma comparisonSpan :
    ComparisonSpan ThroughStrand.verticalArc (strandCategory F i.1) (unitObj U (C.strandUnit i))
      (strandInclusion G i)
      (B.left.app (strandContext C i)) (B.right.app (strandContext C i)) :=
  ⟨constantInclusion_ff B.stepped ThroughStrand.unitBoundary.signature _, (B.clean _).1,
      (B.finiteNonzeroFibers _).1,
    (unitObj_natural B.left _).trans (equivariantModels G C i),
    (unitObj_natural B.right _).trans (eval_strandUnit F C i)⟩

def mark (B : ComparisonDiagram C U G F) (a : StrandDot G) (i : ScaledPrism) :
    EndClass _ (strandCategory F i.1) :=
  (B.comparisonSpan i).scale a.dot

def halfScale : ScaleFamily := ScaleFamily.const ⟨1 / 2, by constructor <;> norm_num⟩

include B a in
lemma liftingAxioms : ConcentratedStrands F := by
  intro h c e
  obtain rfl : c = signedStrand K h := StrandGrammar.shape_eq_strand_iff.mp e
  exact (B.comparisonSpan (h, halfScale)).preserves_concentratedEnd a.concentrated

lemma shift {i j : ScaledPrism} (r : i ⟶ j) :
    MapsClass (F.map (step_active r.1 (single (signedStrand K i.1)))) (B.mark a i)
      (B.mark a j) := by
  let t :=
    (singletonContext ThroughStrand.unitBoundary.signature (productParameter i)).active_step
      (parameterFunctor.map r).unop
  have e : strandInclusion G i ≫ G.map t = 𝟙 _ ≫ strandInclusion G j :=
    (constantInclusion_slide ..).trans (Category.id_comp _).symm
  have l := (B.left.natural (step_active r (single (C.admissibleStrand i)))).symm
  have m := (B.right.natural (step_active r (single (C.admissibleStrand i)))).symm
  exact (B.comparisonSpan i).sends (B.comparisonSpan j) e l m
    (unitObj_step U (C.strandUnit i) r (C.pull_strandUnit r)) (MapsClass.id a.dot)

lemma constant [IsConnected ScaleFamily] (p : Topology.Prismᵒᵖ) (s t : ScaleFamily) :
    B.mark a (p, s) = B.mark a (p, t) := by
  let f : ScaleFamily → EndClass _ (strandCategory F p) := fun t => B.mark a (p, t)
  refine constant_of_preserves_morphisms f ?_ s t
  intro s t r
  have h := B.shift a (show (p, s) ⟶ (p, t) from (𝟙 _, r))
  have e := F.map_id (singleColor (signedStrand K p))
  exact (MapsClass.id _).unique (diskEquivalence_eq h e)

private def canon (F : ActionDiagrams (ChamberFamily.inputPoints K)) {p : Topology.Prismᵒᵖ}
    (c : ExtendedSitePresheaf (ChamberFamily.inputPoints K) p) (e : c = signedStrand K p)
    (d : EndClass _ (strandCategory F p)) :
    EndClass _ (strandUnitObject F c (StrandGrammar.shape_eq_strand_iff.mpr e)) :=
  e.symm ▸ d

def dotAction (B : ComparisonDiagram C U G F) (a : StrandDot G) :
    StrandClass F where
  classAt {p} c h := canon F c (StrandGrammar.shape_eq_strand_iff.mp h) (B.mark a (p, halfScale))
  degree {p} c h := by
    obtain rfl : c = signedStrand K p := StrandGrammar.shape_eq_strand_iff.mp h
    exact (B.comparisonSpan (p, halfScale)).degree a.gr
  natural {p q} r c h _ := by
    obtain rfl : c = signedStrand K p := StrandGrammar.shape_eq_strand_iff.mp h
    exact B.shift a (show (p, halfScale) ⟶ (q, halfScale) from (r, 𝟙 _))

lemma extendedSite [IsConnected ScaleFamily] :
    (B.dotAction a).classAt (signedStrand K i.1) rfl = B.mark a i :=
  B.constant a _ halfScale i.2

lemma keeps {U' : ScaledDiagrams D} {G' : GlobalDiagram .bare}
    {F' : ActionDiagrams (ChamberFamily.inputPoints K)}
    (B' : ComparisonDiagram C U' G' F') {a : StrandDot G} {b : StrandDot G'}
    (f : G ⟶ G') (r : F ⟶ F') (k : U ⟶ U')
    (l : ∀ x, B.left.app x ≫ f.app (D.realize.totalMap.obj x) =
      k.app x ≫ B'.left.app x)
    (m : ∀ x, B.right.app x ≫ r.app (D.forgetCondition.totalMap.obj x) =
      k.app x ≫ B'.right.app x) (h : a.PreservesDot b f) :
    (B.dotAction a).Keeps (B'.dotAction b) r := by
  intro p c e
  obtain rfl : c = signedStrand K p := StrandGrammar.shape_eq_strand_iff.mp e
  exact (B.comparisonSpan (p, halfScale)).sends (B'.comparisonSpan _)
    (constantInclusion_nat f _ _) (l _) (m _) (unitObj_natural k _) h

private lemma equivariantModels_square {A B E S : DGCat} (l : A ⟶ S) (m : B ⟶ E)
    (f : A ⟶ opp.obj B) (r : S ⟶ opp.obj E)
    (p : B ⟶ A) (t : E ⟶ S)
    (h : f ≫ opp.map m = l ≫ r)
    (w : p ≫ l = m ≫ t) :
    l ≫ r ≫ opp.map t = (f ≫ opp.map p) ≫ opp.map l := by
  rw [assoc, ← opp.map_comp, w, opp.map_comp, ← assoc f, h, assoc]

lemma mirror {G : GlobalDiagram .bare} (w : Mirror G) (i : ScaledPrism) :
    strandInclusion G i ≫ w.component (singletonContext ThroughStrand.unitBoundary.signature
        (productParameter i)) ≫
        opp.map (G.map ((vertexUnary ThroughStrand.discFlip).pull (unitPrism _)).active_toArrow) =
      ThroughStrand.turn w ≫ opp.map (strandInclusion G i) :=
  equivariantModels_square _ _ _ _ _ _ (flip_constantInclusion w
      ThroughStrand.unitBoundary.signature _) (push_constantInclusion G ThroughStrand.discFlip _)

variable (R : D.EquivariantApproximation)

abbrev fixedSystem := (opInvolution.diagramInvolution R.reflectionStable.over).Equivariant U

abbrev leftFixed (g : Mirror G) := (R.modelSquare.restriction opInvolution).fixed g

abbrev rightFixed (f : (opInvolution.diagramInvolution (extendedSitePresheafFlop K)).Equivariant
      F) :=
  (opInvolution.pullBetween R.reflectionStable.over (extendedSitePresheafFlop K)
  D.forgetCondition.strictOnSlots.preservesSlots.toPreservesCuts R.reflectionStable.over_forgetCondition).fixed f

lemma equivariantModels_turn (g : Mirror G) (C : D.RealizesInsertions) (i : ScaledPrism) :
    strandInclusion G i ≫ (leftFixed R g).component (strandContext C i) =
      ThroughStrand.turn g ≫ opp.map (strandInclusion G i) :=
  ComparisonDiagram.mirror g i

lemma eval_strandUnit_turn (f : (opInvolution.diagramInvolution
        (extendedSitePresheafFlop K)).Equivariant F) (C : D.RealizesInsertions) (i : ScaledPrism) :
    (rightFixed R f).component (strandContext C i) =
      f.component (singleColor (signedStrand K i.1)) :=
  (f.component_pull (i := R.reflectionStable.over)
      D.forgetCondition.strictOnSlots.preservesSlots.toPreservesCuts
      R.reflectionStable.over_forgetCondition (strandContext C i)).trans (Category.comp_id _)

lemma unitObj_turn (u : fixedSystem (U := U) R) (C : D.RealizesInsertions) (i : ScaledPrism) :
    (u.component (strandContext C i)).obj (unitObj U (C.strandUnit i)) =
      unitObj U (C.strandUnit i) :=
  unitObj_reflectionPlacement R.reflectionStable.reversal U u.hom (C.strandUnit i)
    (v := C.strandUnit i) (C.eq_strandUnit _)

lemma equivariant (u : fixedSystem (U := U) R) (g : Mirror G)
    (f : (opInvolution.diagramInvolution (extendedSitePresheafFlop K)).Equivariant F)
    (l : u.Intertwines (leftFixed R g) B.left)
    (m : u.Intertwines (rightFixed R f) B.right)
    (h : a.Symmetric g) :
    (B.dotAction a).RespectsMirror (B.dotAction a) (extendedSitePresheafMinus K) f.hom := by
  intro p c e _
  obtain rfl : c = signedStrand K p := StrandGrammar.shape_eq_strand_iff.mp e
  let i : ScaledPrism := (p, halfScale)
  have t := (B.comparisonSpan i).equivariant (equivariantModels_turn R g C i)
    ((u.equivariant_component_iff ..).mp l (strandContext C i))
    ((u.equivariant_component_iff ..).mp m (strandContext C i))
    (unitObj_turn R u C i) h
  exact diskEquivalence_eq t (eval_strandUnit_turn R f C i)

end ComparisonDiagram

end

section
open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.CategoryTheory.DG.DGCat OAI.CategoryTheory.StrictBar StrandInsertion
  OAI.Algebra.BigradedComplex
attribute [local instance] relativeDK

variable {K : ChamberFamily.{0}} {D : SmallScaleModel (ChamberFamily.inputPoints K)}
  {C : D.RealizesInsertions}

namespace ComparisonDiagram

variable {U : ScaledDiagrams D} {G : GlobalDiagram .bare}
  {F : ActionDiagrams (ChamberFamily.inputPoints K)}
  (B : ComparisonDiagram C U G F) (a : StrandDot G)

lemma left_signal (i : ScaledPrism) :
    ∃ c : EndClass _ (unitObj (pullbackContext D.realize G) (C.strandUnit i)),
      MapsClass (B.left.app _) ((B.comparisonSpan i).strandInsertion a.dot) c ∧
      MapsClass (strandInclusion G i) a.dot c := by
  let e := (equivariantModels G C i).symm
  let c := mapClass (strandInclusion G i) e a.dot
  have h : MapsClass (strandInclusion G i) a.dot c := ⟨e, rfl⟩
  have z := (MapsClass.here (strandInclusion G i) a.dot).right (g := 𝟙 _)
    (diskEquivalence_eq h (Category.comp_id _).symm)
  exact ⟨_, diskEquivalence_eq (((B.comparisonSpan i).strandInsertion_in a.dot).comp z)
      (Category.comp_id _), h⟩

lemma right_signal (i : ScaledPrism) :
    ∃ c : EndClass _ (unitObj (pullbackContext D.forgetCondition F) (C.strandUnit i)),
      MapsClass (B.right.app _) ((B.comparisonSpan i).strandInsertion a.dot) c ∧
      MapsClass (𝟙 _) c (B.mark a i) := by
  let e := unitObj_natural B.right (C.strandUnit i)
  have h : MapsClass (B.right.app _) ((B.comparisonSpan i).strandInsertion a.dot) _ := ⟨e, rfl⟩
  exact ⟨_, h, h.right (diskEquivalence_eq ((B.comparisonSpan i).strandInsertion_out a.dot)
        (Category.comp_id _).symm)⟩

section
variable {A N L T : DGCat}

/-- Two spans into a left/right pair which have a common refinement. -/
def Overlap (u : N ⟶ L) (y : N ⟶ T) (β : A ⟶ L) (δ : A ⟶ T) : Prop :=
  ∃ (E : DGCat) (α : E ⟶ A) (γ : E ⟶ N),
    trivialFib DGCat α ∧ α ≫ β = γ ≫ u ∧ α ≫ δ = γ ≫ y

end
section
variable {J : Type} [SmallCategory J] [HasProjections J]
  {N L T : SplitDiagram J DGCat}
  {S : ActionDiagram J} {f : S.pair ⟶ S.site} {h : Active f}
  {b : EndClass _ (insertedUnit N S)} {c : EndClass _ (insertedUnit L S)}
  {d : EndClass _ (insertedUnit T S)}
  {u : N ⟶ L} {y : N ⟶ T}
  {A M : DGCat}
  {β : A ⟶ L.obj S.site} {δ : A ⟶ T.obj S.site}

lemma reprise
    (cleanL : L.Segal) (cleanT : T.Segal) (clean : WeakEq u)
    (l : MapsClass (u.app _) b c) (r : MapsClass (y.app _) b d)
    (ok : PortAction.ActsBy T S h d) (o : Overlap (u.app _) (y.app _) β δ)
    (m : M ⟶ A) (x : M.Obj) (q : EndClass _ x)
    (w : CategoryTheory.StrictBar.ActsBy L S h ((m ≫ β).obj x) c (mapClass (m ≫ β) rfl q)) :
    CategoryTheory.StrictBar.ActsBy T S h ((m ≫ δ).obj x) d (mapClass (m ≫ δ) rfl q) := by

  obtain ⟨_, α, _, e, s, t⟩ := o
  have n := ((SplitDiagram.segalBelow_iff_weakEq clean (fun _ => True)).mpr
    (cleanL.below _)).segal
  erw [MapsClass.mapClass_comp m β rfl rfl q] at w
  erw [MapsClass.mapClass_comp m δ rfl rfl q]
  exact preserves_dot_action s t (n _).1 (cleanL _).1 (cleanT _).1
    (clean _).1 (dk_trivialFib e).1 e.1 l r ok (m.obj x) _ w

end

abbrev rises (G : GlobalDiagram .bare) (x : TotalContext D.AdmissibleSite) :=
  G.map (step_active (parameterProjection x.base).op
    ((project (ChamberFamily.inputPoints K)).totalMap.obj (D.forgetSiteCondition.totalMap.obj x)).fiber)

def CommutesOverSites (f : SiteComparison G F) : Prop :=
  ∀ x : TotalContext D.AdmissibleSite, Overlap (B.left.app (D.includeSites.totalMap.obj x))
    (B.right.app _) (rises G x) (f.app (D.forgetSiteCondition.totalMap.obj x))

variable {j : (ChamberFamily.inputPoints K).Index} {s : WeightedTangle.Site
    ((ChamberFamily.inputPoints K).chamber j)} {n : s.ports}
  {x : DecoratedTangle s.boundary} {ε : ℝ} (t : SmallScaleModel.PortRealization C j s n x ε)

include t in
lemma actsBy_decoratedOp (h : F.Segal)
    {d : EndClass _ (insertedUnit (pullbackContext D.forgetCondition F) t.actionDiagram)}
    {c : EndClass _ (strandUnitObject F (siteStrandPair j s 1) (strandComponent j s))}
    (w : MapsClass (𝟙 _) d c) (gr : CategoryTheory.BigradedDG.Morita.Homogeneous (0, 2) c) :
    PortAction.ActsBy (pullbackContext D.forgetCondition F) t.actionDiagram t.active d := by

  have l := actsBy (S := unitAction (siteStrandPair j s) (strandComponent j s))
    (h := active_inducedOp (siteStrandPair j s) (siteComponent j s) (strandComponent j s) n n.isLt)
    (h _).1 (fill_inducedOp ..) gr
  intro z
  obtain ⟨q, r, e⟩ := l z
  exact ⟨q, (t.reads_decoratedOp w z q).mpr r, e⟩

lemma strandInclusion_scaledPrism :
    strandInclusion G t.scaledPrism = constantInclusion G ThroughStrand.unitBoundary.signature
      t.baseProjection :=
  congrArg _ (unit_prism _ _)

variable {B} {f : SiteComparison G F}
  [IsConnected ScaleFamily]

abbrev Hit (B : ComparisonDiagram C U G F) (a : StrandDot G)
    (f : SiteComparison G F) (j : (ChamberFamily.inputPoints K).Index)
      (s : WeightedTangle.Site ((ChamberFamily.inputPoints K).chamber j))
    (n : s.ports) (x : DecoratedTangle s.boundary) (k : DotInsertion (s.port n) ε x) : Prop :=
  CategoryTheory.StrictBar.ActsBy F (unitAction (siteStrandPair j s) (strandComponent j s))
    (active_inducedOp (siteStrandPair j s) (siteComponent j s) (strandComponent j s) n n.isLt)
    ((comparisonAtSite f j s).obj x)
    ((B.dotAction a).classAt (siteStrandPair j s 1) (strandComponent j s))
    (mapClass (comparisonAtSite f j s) rfl (k.dotAction a))

include t in
lemma exists_dot_insertion (h : G.Segal) (p : F.Segal) (w : B.CommutesOverSites f) :
    ∃ k : DotInsertion (s.port n) ε x, B.Hit a f j s n x k := by
  obtain ⟨c, l, l'⟩ := B.left_signal a t.scaledPrism
  obtain ⟨d, r, r'⟩ := B.right_signal a t.scaledPrism
  obtain ⟨k, q⟩ := t.reads_bareContexts (diskEquivalence_eq l' (strandInclusion_scaledPrism t))

  replace r' : MapsClass (𝟙 _) d ((B.dotAction a).classAt (signedStrand K t.scaledPrism.1) rfl) :=
    (B.extendedSite a t.scaledPrism).symm ▸ r'
  refine ⟨k, (t.reads_decoratedOp r' _ _).mp ?_⟩
  exact reprise (S := t.actionDiagram) (u := B.left) (y := B.right)
    (h.pull _) (p.pull _) B.clean l r
    (actsBy_decoratedOp t p r' ((B.dotAction a).degree _ _)) (w (singleColor t.admissibleSite))
    (actualInclusion G s.boundary) x (k.dotAction a) q

lemma reads (h : G.Segal) (p : F.Segal) (w : B.CommutesOverSites f) :
    RealizesPortInsertions f a (B.dotAction a) := by
  intro j s ε pos x
  have q (n : s.ports) :
      ∃ k : DotInsertion (s.port n) ε x, B.Hit a f j s n x k :=
    let ⟨t⟩ := C.portRealization j s n x pos
    exists_dot_insertion a t h p w
  choose k hk using q
  exact ⟨k, hk⟩

end ComparisonDiagram

end

open OAI.CategoryTheory.DG _root_.CategoryTheory Category SpatialAlgebra
  OAI.CategoryTheory.StrictBar OAI.CategoryTheory.DG.DGCat
attribute [local instance] relativeDK relativeCluster

variable {J : Type} [SmallCategory J] {S : BareEquivariantModels} {a : StrandDot S.obj}
  {X : J ⥤ BareEquivariantModels} {v : (CategoryTheory.Functor.const J).obj S ⟶ X}
  (H : SingleActionLift S a X v)

abbrev SingleActionLift.post (H : SingleActionLift S a X v) (j : J) :=
  a.post (v.app j).hom (H.bijectiveOnStrand j)

private lemma keeps_change {F G : GlobalDiagram .bare} {a : StrandDot F} {b : StrandDot G}
    {f g : F ⟶ G} (h : a.PreservesDot b g) (e : f = g) : a.PreservesDot b f := by subst g; exact h

lemma SingleActionLift.keeps {i j : J} (f : i ⟶ j) :
    (H.post i).PreservesDot (H.post j) (X.map f).hom := by
  apply (a.preservesDot_post _ (H.bijectiveOnStrand i)).right
  have e : v.app i ≫ X.map f = v.app j :=
    (v.naturality f).symm.trans (Category.id_comp _)
  refine keeps_change (a.preservesDot_post _ (H.bijectiveOnStrand j)) ?_
  exact congrArg (fun k => k.hom) e

lemma SingleActionLift.symmetric (j : J) :
    (H.post j).Symmetric (X.obj j).fixed :=
  (a.preservesDot_post _ _).symmetric (v.app j).equivariant H.symmetry

variable {K : ChamberFamily.{0}} {D : SmallScaleModel (ChamberFamily.inputPoints K)}
  {R : D.EquivariantApproximation} (C : D.RealizesInsertions)
  (L : LiftDiagram R.modelSquare X)

namespace LiftAction

def comparisonDiagram (H : SingleActionLift S a X v) (C : D.RealizesInsertions)
    (L : LiftDiagram R.modelSquare X)
    (j : J) : ComparisonDiagram C
      (L.U.obj j).obj (X.obj j).obj (L.F.obj j).obj :=
  ⟨(L.u.app j).hom, (L.y.app j).hom, L.clean j, L.clean_y j, H.steps j⟩

abbrev functorLift (H : SingleActionLift S a X v) (C : D.RealizesInsertions)
    (L : LiftDiagram R.modelSquare X) (j : J) :=
  (comparisonDiagram H C L j).dotAction (H.post j)

lemma keeps {i j : J} (f : i ⟶ j) :
    (functorLift H C L i).Keeps (functorLift H C L j) (L.F.map f).hom :=
  (comparisonDiagram H C L i).keeps (comparisonDiagram H C L j)
    (X.map f).hom (L.F.map f).hom (L.U.map f).hom
    (fun x => congrArg (fun k => k.hom.app x) (L.u.naturality f).symm)
    (fun x => congrArg (fun k => k.hom.app x) (L.y.naturality f).symm)
    (H.keeps f)

lemma equivariant (j : J) :
    (functorLift H C L j).RespectsMirror (functorLift H C L j) (extendedSitePresheafMinus K)
      (L.F.obj j).fixed.hom :=
  (comparisonDiagram H C L j).equivariant _ R (L.U.obj j).fixed (X.obj j).fixed (L.F.obj j).fixed
    (L.u.app j).equivariant (L.y.app j).equivariant (H.symmetric j)

abbrev liftAction (L : LiftDiagram R.modelSquare X) (j : J) :
    SiteComparison (X.obj j).obj (L.F.obj j).obj :=
  (L.lift.app j).hom

private lemma uncast {A B C : DGCat} {f : A ⟶ B} {g : B ⟶ C} {k : A ⟶ C}
    (h : f ≫ g ≫ 𝟙 _ = k) : f ≫ g = k :=
  (congrArg (f ≫ ·) (Category.comp_id g).symm).trans h

lemma commutesOverSites (j : J) :
    (comparisonDiagram H C L j).CommutesOverSites (liftAction L j) :=
  fun x => ⟨_, (L.z.app j).hom.app x, (L.link.app j).hom.app x,
    L.fine j x, L.src j x, uncast (L.tgt j x)⟩

lemma reads (j : J) :
    RealizesPortInsertions (((restrictBareEquivariant K).map (v.app j)).hom ≫ liftAction L j) a
      (functorLift H C L j) := by
  have : IsConnected ScaleFamily := R.admissibleColors_aspherical.base.connected
  exact (ComparisonDiagram.reads (H.post j) (H.segal j) (L.segalTransport j).segal
    (commutesOverSites H C L j)).pre _ (a.preservesDot_post _ _)

def ascend (H : SingleActionLift S a X v) (C : D.RealizesInsertions)
    (L : LiftDiagram R.modelSquare X)
    (d : ∀ j, (L.F.obj j).obj.AcyclicMatching) :
    LiftedActionDiagram K S a X v where
  diagram := L.F
  lift := L.lift
  dk_lift := L.we
  invariantUnderPullback j := (L.segalTransport j).steps
  segal j := (L.segalTransport j).segal
  sharp := d
  liftingAxioms j := (comparisonDiagram H C L j).liftingAxioms (H.post j)
  functorLift := functorLift H C L
  keeps f := keeps H C L f
  equivariant := equivariant H C L
  reads := reads H C L

end LiftAction

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

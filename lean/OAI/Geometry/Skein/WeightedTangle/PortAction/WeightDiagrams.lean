import OAI.CategoryTheory.DG.DGCat.TrivialFibration
import OAI.CategoryTheory.WeightedDiagram.IndexCategory
import OAI.Geometry.Skein.WeightedTangle.PortAction.ComparisonSpan
import OAI.Geometry.Skein.WeightedTangle.PortAction.SmallScales

/-!
A diagram of weighted sites compares a port insertion with the action on ordinary sites through
fully faithful inclusions.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.CategoryTheory.StrictBar OAI.CategoryTheory.DG.DGCat
  OAI.Algebra.BigradedComplex
attribute [local instance] DGCat.relativeDK
universe u v

section
variable (K : ChamberFamily)

abbrev ActionDiagrams := SplitDiagram (TotalContext (ExtendedSitePresheaf K)) DGCat

abbrev SiteDiagrams := SplitDiagram (TotalContext (IndexedSitePresheaf K)) DGCat

abbrev restrictBare : GlobalDiagram .bare ⥤ SiteDiagrams K :=
  (project K).strictOnSlots.preservesSlots.toPreservesCuts.pull DGCat

abbrev extendedSitePresheafStudy : ActionDiagrams K ⥤ SiteDiagrams K :=
  (includeSites K).strictOnSlots.preservesSlots.toPreservesCuts.pull DGCat

variable {K}

def IndexedSite.intertwines (s : IndexedSite K P) : Fin 2 → ExtendedSitePresheaf K (.op P) :=
  fun i => if i = 0 then s.extendedSite else ExtendedSite.strand

abbrev ConstantSite (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) :
    IndexedSitePresheaf K (.op Topology.Prism.unit) :=
  ⟨j, EnumeratedSiteFamily.const s⟩

abbrev siteStrandPair (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) :=
  IndexedSite.intertwines (ConstantSite j s)

variable (j : K.Index) (s : WeightedTangle.Site (K.chamber j))

lemma siteComponent : StrandGrammar.shape (siteStrandPair j s 0) ≠ PortShape.strand :=
  (ConstantSite j s).extendedSite_ne

lemma strandComponent : StrandGrammar.shape (siteStrandPair j s 1) = PortShape.strand := rfl

lemma signedWeight_eq (price : ℕ → ℝ) (n : s.ports) :
    signedWeight s price n =
      (weightedSite (siteStrandPair j s) (siteComponent j s) price).signed ⟨(0 : Fin 1), n⟩ := by
  change (if (s.port n).out then price n else -price n) =
    if (ConstantSite j s).interior.shape.outgoing n then price n else -price n
  rw [show (ConstantSite j s).interior.shape.outgoing n =
      _ from (ConstantSite j s).interior.outgoing_eq n]
  rfl

end

section Agreement

variable {K : ChamberFamily} {F : ActionDiagrams K} {G : GlobalDiagram .bare}

abbrev SiteComparison (G : GlobalDiagram .bare) (F : ActionDiagrams K) :=
  (restrictBare K).obj G ⟶ (extendedSitePresheafStudy K).obj F

abbrev comparisonAtSite (f : SiteComparison G F) (j : K.Index)
    (s : WeightedTangle.Site (K.chamber j)) :
    (actual G s.boundary).toCategory ⟶ F.obj (singleColor (siteStrandPair j s 0)) :=
  actualInclusion G s.boundary ≫ f.app (singleColor (ConstantSite j s))

variable (f : SiteComparison G F)
  (a : StrandDot G) (p : StrandClass F)
  (j : K.Index) (s : WeightedTangle.Site (K.chamber j))
  {ε : ℝ} (x : DecoratedTangle s.boundary)

abbrev RepresentsDotAction (u : PortInsertions s ε x) : Prop :=
  PinClasses (siteStrandPair j s) (siteComponent j s) (strandComponent j s) p
    ((comparisonAtSite f j s).obj x)
    (fun n => mapClass (comparisonAtSite f j s) rfl ((u n).dotAction a))

lemma portInsertions_context (u : PortInsertions s ε x) (price : ℕ → ℝ) :
    mapClass (comparisonAtSite f j s) rfl (u.weightedAction a price) =
      weightedClass (F := F) (siteStrandPair j s) (siteComponent j s) price
        (fun n => mapClass (comparisonAtSite f j s) rfl ((u n).dotAction a)) := by
  rw [PortInsertions.weightedAction, map_sum, weightedClass]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, signedWeight_eq j]

def RealizesPortInsertions : Prop :=
  ∀ j s {ε}, 0 < ε → ∀ x, ∃ u : PortInsertions s ε x, RepresentsDotAction f a p j s x u

variable {f a p}

lemma RealizesPortInsertions.agrees (h : RealizesPortInsertions f a p) (pos : 0 < ε)
    (price : ℕ → ℝ) :
    ∃ (u : PortInsertions s ε x) (v : s.ports → EndClass _ ((comparisonAtSite f j s).obj x)),
      PinClasses (siteStrandPair j s) (siteComponent j s) (strandComponent j s) p
        ((comparisonAtSite f j s).obj x) v ∧
      mapClass (comparisonAtSite f j s) rfl (u.weightedAction a price) =
        weightedClass (F := F) (siteStrandPair j s) (siteComponent j s) price v :=
  let ⟨u, w⟩ := h j s pos x
  ⟨u, _, w, portInsertions_context f a j s x u price⟩

lemma tracks_here {S : ActionDiagram (TotalContext (ExtendedSitePresheaf K))}
    {r : S.pair ⟶ S.site} {hr : Active r} {d : EndClass _ (insertedUnit F S)}
    {z y : (F.obj S.site).Obj} {m : EndClass _ z} {n : EndClass _ y}
    (e : MapsClass (𝟙 _) m n)
    (w : CategoryTheory.StrictBar.ActsBy F S hr y d n) : CategoryTheory.StrictBar.ActsBy F S hr z d m := by
  obtain rfl : z = y := e.obj
  obtain rfl := e.unique (MapsClass.id m)
  exact w

lemma comparisonAtSite_pre {G' : GlobalDiagram .bare} (g : G' ⟶ G) (f : SiteComparison G F) :
    comparisonAtSite ((restrictBare K).map g ≫ f) j s =
      inducedFunctor g s.boundary ≫ comparisonAtSite f j s := by
  unfold comparisonAtSite; rw [inducedFunctor_actualInclusion_assoc]; rfl

lemma RealizesPortInsertions.pre {G' : GlobalDiagram .bare} (g : G' ⟶ G) {a' : StrandDot G'}
    (keep : a'.PreservesDot a g) (h : RealizesPortInsertions f a p) :
    RealizesPortInsertions ((restrictBare K).map g ≫ f) a' p := by
  intro j s ε pos x
  obtain ⟨u, w⟩ := h j s pos x
  refine ⟨u, fun n => tracks_here ?_ (w n)⟩
  refine (MapsClass.here _ _).right ?_
  rw [Category.comp_id, comparisonAtSite_pre]
  exact ((u n).naturality keep).comp (MapsClass.here _ _)

end Agreement

variable (K : ChamberFamily)

def InvariantUnderPullback (F : ActionDiagrams K) : Prop :=
  ∀ {i j : Topology.Prismᵒᵖ} (r : i ⟶ j) (x : TermContext (ExtendedSitePresheaf K i)),
    DKEquivalence (F.map (step_active r x))

abbrev BareEquivariantModels := (reflect .bare).EquivariantObj

abbrev EquivariantSiteModels :=
  (opInvolution.diagramInvolution (indexedSitePresheafFlop K)).EquivariantObj

abbrev EquivariantActions :=
  (opInvolution.diagramInvolution (extendedSitePresheafFlop K)).EquivariantObj

abbrev restrictBareEquivariant : BareEquivariantModels ⥤ EquivariantSiteModels K :=
  (opInvolution.pullBetween (indexedSitePresheafFlop K) (reversal .bare)
    (project (ChamberFamily.inputPoints K)).strictOnSlots.preservesSlots.toPreservesCuts (project_minus K)).equivariantFunctor

abbrev restrictActionsEquivariant : EquivariantActions K ⥤ EquivariantSiteModels K :=
  (opInvolution.pullBetween (indexedSitePresheafFlop K) (extendedSitePresheafFlop K)
    (includeSites (ChamberFamily.inputPoints K)).strictOnSlots.preservesSlots.toPreservesCuts (includeSites_minus K)).equivariantFunctor

structure SingleActionLift (S : BareEquivariantModels) (a : StrandDot S.obj)
    {J : Type u} [Category.{v} J] (X : J ⥤ BareEquivariantModels)
    (v : (CategoryTheory.Functor.const J).obj S ⟶ X) : Prop where
  symmetry : a.Symmetric S.fixed
  bijectiveOnStrand (j : J) : ThroughStrand.BijectiveOnArc (v.app j).hom
  segal (j : J) : (X.obj j).obj.Segal
  steps (j : J) : PrismLocal (X.obj j).obj

structure LiftedActionDiagram (S : BareEquivariantModels) (a : StrandDot S.obj)
    {J : Type u} [Category.{v} J] (X : J ⥤ BareEquivariantModels)
    (v : (CategoryTheory.Functor.const J).obj S ⟶ X) where
  diagram : J ⥤ EquivariantActions K
  lift : (X ⋙ restrictBareEquivariant K) ⟶ (diagram ⋙ restrictActionsEquivariant K)
  dk_lift (j : J) : WeakEq (lift.app j).hom
  invariantUnderPullback (j : J) : InvariantUnderPullback (ChamberFamily.inputPoints K) (diagram.obj j).obj
  segal (j : J) : (diagram.obj j).obj.Segal
  sharp (j : J) : (diagram.obj j).obj.AcyclicMatching
  liftingAxioms (j : J) : ConcentratedStrands (diagram.obj j).obj
  functorLift (j : J) : StrandClass (diagram.obj j).obj
  keeps {i j : J} (g : i ⟶ j) : (functorLift i).Keeps (functorLift j) (diagram.map g).hom
  equivariant (j : J) : (functorLift j).RespectsMirror (functorLift j) (extendedSitePresheafMinus K) (diagram.obj j).fixed.hom
  reads (j : J) :
    RealizesPortInsertions (((restrictBareEquivariant K).map (v.app j)).hom ≫ (lift.app j).hom) a (functorLift j)

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.CategoryTheory.DG.SubstitutionSystem StrandInsertion

def ScaleFamily.const (r : Scale) : ScaleFamily :=
  ⟨.unit, fun _ => r, Topology.AffinePlot.isPL_const Topology.Prism.unit.cell r.val⟩

abbrev atScale (r : Scale) : ScaledPrism := (.op Topology.Prism.unit, ScaleFamily.const r)

lemma atScale_eq (r : Scale) (p q : productParameter (atScale r)) : p = q :=
  congrArg₂ (Topology.Prism.pair (P := .unit) (Q := .unit))
    (Topology.Prism.unit_eq (Topology.Prism.left p) (Topology.Prism.left q))
    (Topology.Prism.unit_eq (Topology.Prism.right p) (Topology.Prism.right q))

variable {K : ChamberFamily.{0}}

abbrev strandSite (K : ChamberFamily.{0}) (h : Topology.Prismᵒᵖ) : ExtendedSitePresheaf K h :=
  ExtendedSite.strand

abbrev strandUnitTerm (K : ChamberFamily.{0}) (h : Topology.Prismᵒᵖ) :
    Term (nil (strandSite K h)) (strandSite K h) :=
  StrandGrammar.nullaryTerm _ rfl

abbrev constantArc (P : Topology.Prism) := constantFamilyObjectFamily P ThroughStrand.verticalArc

abbrev arcInsertion (K : ChamberFamily.{0}) (i : ScaledPrism) :
    BareOperation i (nil (strandSite K i.1)) (strandSite K i.1) :=
  Operation.null _ (constantArc _)

abbrev actionTerm (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) (n : s.ports) :=
  portInsertion (siteStrandPair j s) (siteComponent j s) (strandComponent j s) n n.isLt

section

variable {p : Topology.Prismᵒᵖ} (d : Fin 2 → BareContexts p)

def pairInputs (u : ObjectFamily (d 0)) (v : ObjectFamily (d 1)) (a : Fin 2) : ObjectFamily (d a) :=
  Fin.cases u (Fin.cases v (fun i => i.elim0)) a

end

abbrev stagePair (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) (r : Scale) :=
  associatedBareSite (atScale r) ∘ siteStrandPair j s

abbrev slotTest (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) (r : Scale) :=
  Operation (stagePair j s r) (stagePair j s r 0)

structure PortTest (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) (n : s.ports)
    (r : Scale) (g : slotTest j s r) (x : DecoratedTangle s.boundary) (ε : ℝ) : Prop where
  atSmallDepth (p) (h : 1 ∈ g.used) : NearPort (s.port n) ε (g.leg p h).embedding.f
  tested : g.evaluate (pairInputs _ (constantFamilyObjectFamily _ x) (constantArc _)) = constantFamilyObjectFamily _ x

structure SmallScaleModel.RealizesInsertions (D : SmallScaleModel K) : Prop where
  admissible (i : ScaledPrism) : D.admissible i (strandSite K _)
  uniqueStrand (i : ScaledPrism) (g : BareOperation i (nil (strandSite K i.1)) (strandSite K i.1)) :
    D.ok i (strandUnitTerm K i.1) g ↔ g = arcInsertion K i
  site (j : K.Index) (s : WeightedTangle.Site (K.chamber j)) (n : s.ports) (x : DecoratedTangle s.boundary) (ε : ℝ) (h : 0 < ε) :
    ∃ r g, D.admissible (atScale r) (siteStrandPair j s 0) ∧
      D.ok (atScale r) (actionTerm j s n) g ∧ PortTest j s n r g x ε

section
variable {p : Topology.Prismᵒᵖ} (d : Fin 2 → BareContexts p)
  (g : Operation d (d 0))
  (u : ObjectFamily (d 0)) (v : ObjectFamily (d 1))

abbrev nullaryMap : Term (nil (d 1)) (d 0) := Operation.null _ u

abbrev insertionTerms := StrandInsertion.inputPair d (nullaryMap d u)

abbrev substituteUnit : Operation (fun _ : Fin 1 => d 1) (d 0) :=
  g.sub _ (insertionTerms d u).apart

lemma substituteUnit_say :
    (substituteUnit d g u).evaluate (fun _ => v) = g.evaluate (pairInputs d u v) := by
  have h :
      (fun a => Operation.evaluate ((insertionTerms d u).term a) (fun _ => v)) = pairInputs d u v :=
    funext fun a => Fin.cases (by rfl) (fun b => Fin.cases (by rfl) (fun c => c.elim0) b) a
  exact congrArg g.evaluate h

variable (h : 1 ∈ g.used)

include h

lemma substituteUnit_used : (0 : Fin 1) ∈ (substituteUnit d g u).used :=
  ⟨⟨_, h⟩, rfl⟩

lemma substituteUnit_leg (t) :
    (substituteUnit d g u).leg t (substituteUnit_used d g u h) = g.leg t h := by
  refine (g.leg_sub _ (insertionTerms d u).apart t h (j := (0 : Fin 1)) rfl).trans ?_
  exact (congrArg (Leg.seq · _) (Operation.leg_var (fun _ : Fin 1 => d 1) 0 t)).trans (Leg.id_seq _)

abbrev includeContext := Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat BareContexts) p

lemma substituteUnit_shot :
    ∃ f : SpatialAlgebra.Unary (d 1) (d 0), f.toArrow = includeContext.map (insertionTerms d u ≫
        asArrow g) ∧
      f.apply v = g.evaluate (pairInputs d u v) ∧
      ∀ t, f.legAt t = g.leg t h := by
  obtain ⟨f, e⟩ := (substituteUnit d g u).exists_unary 0 (by
    ext a; obtain rfl := Subsingleton.elim a 0
    exact iff_of_true (substituteUnit_used d g u h) rfl)
  refine ⟨f, Index.ext rfl ?_, ?_, fun t => ?_⟩
  · intro a
    obtain rfl := @Subsingleton.elim (Fin 1) _ a 0
    exact e
  · exact (congrArg (Operation.evaluate · (fun _ => v)) e).trans (substituteUnit_say d g u v)
  · exact (f.leg_atInput (u := fun _ : Fin 1 => d 1) 0 t).symm.trans
      ((Operation.leg_congr e _ _ _).trans (substituteUnit_leg d g u h _))

end

abbrev unitPrism (P : Topology.Prism) : P ⟶ Topology.Prism.unit :=
  Topology.Prism.const P Topology.Prism.unit.point

lemma atScale_constant {b : WeightedTangle.Boundary M} {c : WeightedTangle.Boundary N}
    (r : Scale) (f : SpatialAlgebra.Unary (constantFamily (productParameter (atScale r)) b)
        (constantFamily _ c))
    (p : productParameter (atScale r)) :
    (vertexUnary (f.op p)).pull (unitPrism (productParameter (atScale r))) = f :=
  OperationFamily.ext (by intro q; obtain rfl := atScale_eq r p q; rfl) rfl

lemma PortTest.exists_insertion {j : K.Index} {s : WeightedTangle.Site (K.chamber j)} {n : s.ports}
    {r : Scale} {g : slotTest j s r} {x : DecoratedTangle s.boundary} {ε : ℝ}
    (a : PortTest j s n r g x ε) (h : 1 ∈ g.used) :
    ∃ k : DotInsertion (s.port n) ε x,
      ((vertexUnary k.op).pull (unitPrism (productParameter (atScale r)))).toArrow =
        includeContext.map (insertionTerms (stagePair j s r) (constantFamilyObjectFamily _ x) ≫
            asArrow g) := by
  obtain ⟨f, e, u, v⟩ := substituteUnit_shot _ g (constantFamilyObjectFamily _ x) (constantArc _) h
  let p := (productParameter (atScale r)).point
  have hit := congrArg (fun n => n.get p) (u.trans a.tested)
  have tiny : NearPort (s.port n) ε (f.legAt p).embedding.f := by rw [v]; exact a.atSmallDepth p h
  refine ⟨⟨f.op p, tiny, hit⟩, (congrArg Unary.toArrow (atScale_constant
          (b := ThroughStrand.unitBoundary.signature) (c := s.boundary) r f p)).trans e⟩

open OAI.CategoryTheory.StrictBar OAI.CategoryTheory.DG.DGCat
attribute [local instance] relativeDK

abbrev singletonContext (b : WeightedTangle.Boundary M) (P : Topology.Prism) :=
  singleton (constantFamily P b)

def constantInclusion (G : GlobalDiagram .bare) (b : WeightedTangle.Boundary M)
    (e : P ⟶ Topology.Prism.unit) :
    (actual G b).toCategory ⟶ G.obj (singletonContext b P) :=
  actualInclusion G b ≫ G.map ((singletonContext b Topology.Prism.unit).active_step e)

lemma constantInclusion_mark (G : GlobalDiagram .bare) (b : WeightedTangle.Boundary M)
    (e : P ⟶ Topology.Prism.unit) (x : DecoratedTangle b) :
    (constantInclusion G b e).obj x = mark G (constantFamilyObjectFamily P x).singleton :=
  map_mark G ((singletonContext b Topology.Prism.unit).active_step e) (ofObject x).singleton

lemma constantInclusion_ff {G : GlobalDiagram .bare} (s : PrismLocal G)
    (b : WeightedTangle.Boundary M) (e : P ⟶ Topology.Prism.unit) :
    QuasiFullyFaithful (constantInclusion G b e) :=
  (ff_actualInclusion G b).comp (s (singletonContext b Topology.Prism.unit) e).1

lemma constantInclusion_nat {G G' : GlobalDiagram .bare} (f : G ⟶ G')
    (b : WeightedTangle.Boundary M) (e : P ⟶ Topology.Prism.unit) :
    constantInclusion G b e ≫ f.app _ = inducedFunctor f b ≫ constantInclusion G' b e := by
  rw [constantInclusion, constantInclusion, inducedFunctor_actualInclusion_assoc, assoc, f.natural]

lemma unit_prism (d e : P ⟶ Topology.Prism.unit) : d = e :=
  Topology.Prism.ext fun _ => Topology.Prism.unit_eq _ _

lemma constantInclusion_slide (G : GlobalDiagram .bare) (b : WeightedTangle.Boundary M)
    (e : P ⟶ Topology.Prism.unit) (r : Q ⟶ P)
    (e' : Q ⟶ Topology.Prism.unit) :
    constantInclusion G b e ≫ G.map ((singletonContext b P).active_step r) =
      constantInclusion G b e' := by
  obtain rfl := unit_prism e' (r ≫ e)
  rw [constantInclusion, constantInclusion, assoc, ← G.map_comp]
  exact congrArg (_ ≫ ·) (map_congr G ((singletonContext b _).step_comp e r).symm)

@[reassoc] lemma push_constantInclusion (G : GlobalDiagram .bare) {b : WeightedTangle.Boundary M}
    {c : WeightedTangle.Boundary N}
    (f : PhasedTangle.Unary b c) (e : P ⟶ Topology.Prism.unit) :
    push G f ≫ constantInclusion G c e =
      constantInclusion G b e ≫ G.map ((vertexUnary f).pull e).active_toArrow := by
  rw [constantInclusion, constantInclusion, push_actualInclusion_assoc, assoc, ← G.map_comp, ← G.map_comp]
  exact congrArg (_ ≫ ·) (map_congr G ((vertexUnary f).toArrow_step e))

@[reassoc] lemma flip_constantInclusion {G : GlobalDiagram .bare} (w : Mirror G)
    (b : WeightedTangle.Boundary M) (e : P ⟶ Topology.Prism.unit) :
    w.flip b ≫ opp.map (constantInclusion G b.opposite e) =
      constantInclusion G b e ≫ w.component (singletonContext b P) := by
  rw [constantInclusion, constantInclusion, opp.map_comp, flip_actualInclusion_assoc, assoc,
    InvolutionData.Equivariant.component_map]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg opp.map
    (map_congr G (step_minus (x := singletonContext b Topology.Prism.unit) e).symm)))

section
variable {I : Type*} [Category* I] {C : I → Type*}
  [∀ i, SubstitutionSystem (C i)] [IndexedSubstitution C]
  {i j : I} {c d : C i}

omit [Category.{v_1, u_1} I] [IndexedSubstitution C] in
lemma active_singleton (u : Term (nil c) d) : Active (asArrow u) := fun a => Fin.elim0 a

abbrev emptyInputs (C : I → Type*) [∀ i, SubstitutionSystem (C i)] [IndexedSubstitution C]
    {i : I} (c : C i) : IsEmpty (Slot ((fiberIncl C i).obj (nil c))) :=
  inferInstanceAs (IsEmpty (Fin 0))

lemma active_inclusion (u : Term (nil c) d) : Active ((fiberIncl C i).map (asArrow u)) :=
  contextInclusion.active (active_singleton u)

abbrev unitObj (F : SplitDiagram (TotalContext C) DGCat) (u : Term (nil c) d) :
    (F.obj (singleColor d)).Obj :=
  (F.map (active_inclusion u)).obj (emptyObject F (emptyInputs C c))

lemma unitObj_natural {F G : SplitDiagram (TotalContext C) DGCat}
    (f : F ⟶ G) (u : Term (nil c) d) :
    (f.app _).obj (unitObj F u) = unitObj G u :=
  (obj_congr (f.natural (active_inclusion u)) (emptyObject F (emptyInputs C c))).trans
    (congrArg _ (emptyObject_unique G (emptyInputs C c) _))

lemma unitObj_step (F : SplitDiagram (TotalContext C) DGCat)
    (u : Term (nil c) d) (r : i ⟶ j) {v : Term (nil (IndexedSubstitution.carry r c))
        (IndexedSubstitution.carry r d)}
    (h : (IndexedSubstitution.rename r).term u = v) :
    (F.map (step_active r (single d))).obj (unitObj F u) = unitObj F v := by
  subst v
  let v : Term (nil (IndexedSubstitution.carry r c)) (IndexedSubstitution.carry r d) :=
    (IndexedSubstitution.rename r).term u
  have w : F.map (active_inclusion u) ≫ F.map (step_active r (single d)) =
      F.map (step_active r (nil c)) ≫ F.map (active_inclusion v) := by
    rw [← F.map_comp, ← F.map_comp]
    exact map_congr F (Grothendieck.lift_nat (IndexedSubstitution.indexedCat C) r (asArrow u))
  exact (obj_congr w (emptyObject F (emptyInputs C c))).trans
    (congrArg _ (emptyObject_unique F (emptyInputs C (IndexedSubstitution.carry r c)) _))

variable {J : Type*} [Category* J] {D : J → Type*}
  [∀ j, SubstitutionSystem (D j)] [IndexedSubstitution D] {φ : I ⥤ J}

lemma scan_unitObj (p : IndexedSubstitution.Map C D φ)
    (G : SplitDiagram (TotalContext D) DGCat)
    (u : Term (nil c) d) {v : Term (nil (p.send i c)) (p.send i d)}
    (h : (p.map i).term u = v) :
    unitObj (pullbackContext p G) u = unitObj G v := by
  subst v
  let v : Term (nil (p.send i c)) (p.send i d) := (p.map i).term u
  have w := scan_map p G (h := active_singleton u) (g := asArrow v) (k := active_singleton v) rfl
  exact obj_congr w (emptyObject (pullbackContext p G) (emptyInputs C c))

lemma unitObj_reflectionPlacement (p : IndexedSubstitution.Map C D φ)
    {F : SplitDiagram (TotalContext C) DGCat} (G : SplitDiagram (TotalContext D) DGCat)
    (f : F ⟶ (SplitDiagram.post _ opp).obj (pullbackContext p G))
    (u : Term (nil c) d) {v : Term (nil (p.send i c)) (p.send i d)}
    (h : (p.map i).term u = v) :
    (f.app _).obj (unitObj F u) = unitObj G v := by
  refine (unitObj_natural f u).trans (Eq.trans ?_ (scan_unitObj p G u h))
  exact congrArg ((pullbackContext p G).map (active_inclusion u)).obj
    (emptyObject_unique (pullbackContext p G) (emptyInputs C c) _)

end

section
variable {p : Topology.Prismᵒᵖ} (G : GlobalDiagram .bare)

lemma unitObj_null (c d : BareContexts p) (u : ObjectFamily d) :
    unitObj G (c := c) (d := d) (Operation.null _ u) = mark G u.singleton := by
  let k : ObjectTuple ((fiberIncl BareContexts p).obj (nil c)) := fun i => Fin.elim0 i
  unfold unitObj
  rw [← emptyObject_unique G (emptyInputs BareContexts c) (mark G k)]
  exact map_mark G (active_inclusion (c := c) (d := d) (Operation.null _ u)) k

variable {G} {j : K.Index} {s : WeightedTangle.Site (K.chamber j)} {n : s.ports}
  {r : Scale} {g : slotTest j s r} {x : DecoratedTangle s.boundary} {ε : ℝ}

lemma diskEquivalence_eq {A B : DGCat} {u : A.Obj} {v : B.Obj}
    {a : EndClass A u} {b : EndClass B v}
    {f g : A ⟶ B} (w : MapsClass f a b) (e : f = g) :
    MapsClass g a b := by subst g; exact w

lemma PortTest.exists_compatible_insertion
    (a : PortTest j s n r g x ε)
    (e : productParameter (atScale r) ⟶ Topology.Prism.unit)
    (h : Active (asArrow (x := pair (stagePair j s r)) g))
    {u : Term (nil (stagePair j s r 1)) (stagePair j s r 1)}
    {c : EndClass _ (insertedUnit (pullAtIndex G _) (actionDiagram (stagePair j s r) u))}
    {b : StrandDot G}
    (w : MapsClass (constantInclusion G ThroughStrand.unitBoundary.signature e) b.dot c) :
    ∃ k : DotInsertion (s.port n) ε x, CategoryTheory.StrictBar.ActsBy (pullAtIndex G _)
      (actionDiagram (stagePair j s r) u)
      h ((constantInclusion G s.boundary e).obj x) c (mapClass (constantInclusion G s.boundary e)
          rfl (k.dotAction b)) := by
  obtain rfl := unit_prism e (unitPrism _)
  let d := stagePair j s r
  obtain ⟨_, t⟩ := (TermContext.active_iff _).mp h (1 : Fin 2)
  obtain ⟨k, f⟩ := a.exists_insertion t
  refine ⟨k, tapped d _ (nullaryMap d (constantFamilyObjectFamily _ x)) _ ?_ (w.right ?_)⟩
  · exact (unitObj_null G _ _ (constantFamilyObjectFamily _ x)).trans
      (constantInclusion_mark ..).symm

  · refine diskEquivalence_eq ((k.signal b).comp (MapsClass.here (constantInclusion G _ _) _)) ?_
    rw [push_constantInclusion]
    exact congrArg (_ ≫ ·) (map_congr G f)

end

namespace SmallScaleModel

variable {D : SmallScaleModel K} (C : D.RealizesInsertions) {i : ScaledPrism}

def RealizesInsertions.admissibleStrand (C : D.RealizesInsertions) (i : ScaledPrism) :
    D.AdmissibleColor i :=
  ⟨_, C.admissible i⟩

def RealizesInsertions.strandUnit (i : ScaledPrism) :
    Term (nil (C.admissibleStrand i)) (C.admissibleStrand i) :=
  ⟨_, _, (C.uniqueStrand i _).mpr rfl⟩

lemma RealizesInsertions.eq_strandUnit (v : Term (nil (C.admissibleStrand i))
      (C.admissibleStrand i)) :
    v = C.strandUnit i := by
  have h : LiftedOperation.decoratedOp v = strandUnitTerm K i.1 :=
    StrandGrammar.eq_nulla rfl _ (eq_empty_of_isEmpty _)
  exact LiftedOperation.ext h ((C.uniqueStrand i _).mp (h ▸ LiftedOperation.ok v))

lemma RealizesInsertions.pull_strandUnit {j : ScaledPrism} (r : i ⟶ j) :
    (IndexedSubstitution.rename r).term (C.strandUnit i) = C.strandUnit j :=
  C.eq_strandUnit _

structure PortRealization (C : D.RealizesInsertions) (j : K.Index)
    (s : WeightedTangle.Site (K.chamber j)) (n : s.ports)
    (x : DecoratedTangle s.boundary) (ε : ℝ) where
  r : Scale
  admissible : D.admissible (atScale r) (siteStrandPair j s 0)
  bareOperation : slotTest j s r
  ok : D.ok (atScale r) (actionTerm j s n) bareOperation
  portTest : PortTest j s n r bareOperation x ε

lemma RealizesInsertions.portRealization (j : K.Index) (s : WeightedTangle.Site (K.chamber j))
    (n : s.ports)
    (x : DecoratedTangle s.boundary) {ε : ℝ} (h : 0 < ε) : Nonempty (PortRealization C j s n x ε) :=
  let ⟨r, g, a, b, c⟩ := C.site j s n x ε h
  ⟨⟨r, a, g, b, c⟩⟩

namespace PortRealization

variable {C} {j : K.Index} {s : WeightedTangle.Site (K.chamber j)} {n : s.ports}
  {x : DecoratedTangle s.boundary} {ε : ℝ} (t : PortRealization C j s n x ε)

abbrev scaledPrism := atScale t.r

def admissibleSite : D.AdmissibleSite t.scaledPrism := ⟨ConstantSite j s, t.admissible⟩

def slots (a : Fin 2) : D.AdmissibleColor t.scaledPrism := ⟨siteStrandPair j s a, by
  have h : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl
  · exact t.admissible
  · exact C.admissible _⟩

abbrev link : Term (nil (t.slots 1)) (t.slots 1) :=
  C.strandUnit t.scaledPrism

def insertionTerm : Term (pair t.slots) (t.slots 0) := ⟨_, _, t.ok⟩

abbrev actionDiagram := StrandInsertion.totalActionDiagram t.slots t.link

lemma insertion_active : Active (asArrow t.insertionTerm) :=
  (TermContext.active_iff _).mpr fun a => ⟨(0 : Fin 1), show a ∈ used (actionTerm j s n) by
    rw [actionTerm, used_portInsertion]; trivial⟩

abbrev actionArrow := (fiberIncl D.AdmissibleColor _).map (asArrow t.insertionTerm)

lemma active : Active t.actionArrow :=
  contextInclusion.active t.insertion_active

lemma reads_decoratedOp {F : ActionDiagrams K}
    {b : EndClass _ (insertedUnit (pullbackContext D.forgetCondition F) t.actionDiagram)}
    {c : EndClass _ (strandUnitObject F (siteStrandPair j s 1) (strandComponent j s))}
    (w : MapsClass (𝟙 _) b c)
    (z : (F.obj (singleColor (siteStrandPair j s 0))).Obj)
    {y : (F.obj (singleColor (siteStrandPair j s 0))).Obj} (d : EndClass _ y) :

    CategoryTheory.StrictBar.ActsBy (pullbackContext D.forgetCondition F) t.actionDiagram t.active z b d ↔
      CategoryTheory.StrictBar.ActsBy F (StrandInsertion.unitAction (siteStrandPair j s) (strandComponent j s))
        (StrandInsertion.active_inducedOp (siteStrandPair j s) (siteComponent j s) (strandComponent j s) n n.isLt) z c d :=
  tracks_pullAtIndex D.forgetCondition F t.slots (u := t.link)
    (h := t.insertion_active) (k := StrandInsertion.active_read (siteStrandPair j s) (siteComponent j s) (strandComponent j s) n n.isLt)
    rfl rfl w z d

abbrev baseProjection := parameterProjection t.scaledPrism

lemma reads_bareContexts {G : GlobalDiagram .bare} {a : StrandDot G}
    {b : EndClass _ (insertedUnit (pullbackContext D.realize G) t.actionDiagram)}
    (w : MapsClass (constantInclusion G ThroughStrand.unitBoundary.signature t.baseProjection) a.dot
        b) :
    ∃ k : DotInsertion (s.port n) ε x, CategoryTheory.StrictBar.ActsBy (pullbackContext D.realize G)
      t.actionDiagram t.active ((constantInclusion G s.boundary t.baseProjection).obj x) b
      (mapClass (constantInclusion G s.boundary t.baseProjection) rfl (k.dotAction a)) := by
  let v := (D.realize.map _).term t.link
  have h : Active (asArrow (x := pair (stagePair j s t.r)) t.bareOperation) :=
    (D.realize.map _).preservesSlots_raw.active t.insertion_active
  have e : insertedUnit (pullbackContext D.realize G) t.actionDiagram =
      insertedUnit (pullAtIndex G _) (StrandInsertion.actionDiagram (stagePair j s t.r) v) :=
    scan_unitObj D.realize G t.link (v := v) rfl
  have z : MapsClass (𝟙 _) b (mapClass (𝟙 _) e b) := ⟨e, rfl⟩

  obtain ⟨k, r⟩ := t.portTest.exists_compatible_insertion t.baseProjection h (u := v)
    (diskEquivalence_eq (w.comp z) (Category.comp_id _))
  exact ⟨k, (tracks_pullAtIndex D.realize G t.slots (u := t.link) (v := v)
    (h := t.insertion_active) (k := h) rfl rfl z _ _).mpr r⟩

end PortRealization
end SmallScaleModel

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.CategoryTheory.WeightedDiagram OAI.CategoryTheory.DG.DGCat

namespace WeightDiagram

private def proj : ∀ j : WeightIndex, WeightIndex.base ⟶ j
  | .base => 𝟙 _
  | .weighted => WeightIndex.includeZero

variable {S : PhasePair} (R : S.Reflection)

abbrev src : BareEquivariantModels := ⟨S.globalDiagram .bare, R.mirror .bare⟩

variable {R} (W : WeightSystem R)

def coneLeg : ∀ j : WeightIndex, src R ⟶ W.diagram.obj j
  | .base => W.enter
  | .weighted => W.enter ≫ W.diagram.map WeightIndex.includeZero

private lemma lead_eq (j : WeightIndex) :
    coneLeg W j = W.enter ≫ W.diagram.map (proj j) := by
  cases j
  · rw [proj, W.diagram.map_id, Category.comp_id]; rfl
  · rfl

def lineup : (CategoryTheory.Functor.const WeightIndex).obj (src R) ⟶ W.diagram where
  app := coneLeg W
  naturality i j f := by
    rw [lead_eq, lead_eq, assoc, ← W.diagram.map_comp]
    have e : proj i ≫ f = proj j := by
      change WeightIndex.Hom i j at f
      cases f <;> (try cases i) <;> rfl
    rw [e]
    exact Category.id_comp _

lemma up_ff (x : UnmarkedIndex) (hx : arity x = 1) :
    QuasiFullyFaithful ((W.diagram.map WeightIndex.includeZero).hom.app x) := by
  let f := (W.diagram.map WeightIndex.includeZero).hom.app x
  let g := (W.diagram.map WeightIndex.forget).hom.app x
  have id : f ≫ g = 𝟙 _ :=
    congrArg (fun h => SplitDiagram.Hom.app (InvolutionData.EquivariantObj.Hom.hom h) x) (WeightIndex.map_includeZero_forget W.diagram)

  have t : QuasiFullyFaithful (f ≫ g) := by rw [id]; exact ((weakEq_morita _).mp (WeakEq.iso _)).1
  intro a b
  exact (WeakEq.left (f := DGCat.on f rfl rfl) (g := DGCat.on g rfl rfl)
    (W.pureWeights.quasiOfLe hx (W.pureWeights.zeroSection hx a) (W.pureWeights.zeroSection hx b) (le_refl _))).mp (t a b)

lemma lineup_ff (x : UnmarkedIndex) (hx : arity x = 1) (j : WeightIndex) :
    QuasiFullyFaithful (((lineup W).app j).hom.app x) := by
  cases j
  · exact (W.morita x).1
  · exact (W.morita x).1.comp (up_ff W x hx)

lemma setup (a : StrandDot (S.globalDiagram .bare)) (h : a.Symmetric (R.mirror .bare)) :
    SingleActionLift (src R) a W.diagram (lineup W) where
  symmetry := h
  bijectiveOnStrand j := ThroughStrand.bijectiveOnArc _ (inducedFunctor_ff _ _ (lineup_ff W _ (by
    change Nat.card (Fin 1) = 1
    simp) _))
  segal j := (W.completeSegal j).segal
  steps j := W.steps j

end WeightDiagram

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

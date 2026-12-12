import OAI.CategoryTheory.DG.SimplicialCurvature.Totalization
import OAI.Geometry.Skein.WeightedTangle.PortAction.WeightDiagrams
import OAI.Geometry.Skein.WeightedTangle.Realization.ChangeOfChamber
import OAI.Geometry.Skein.WeightedTangle.Realization.PotentialDiagrams

/-!
Restriction to smaller indexing categories realizes a compatible diagram of potentials on site
families.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SimplicialCurvature
open OAI.CategoryTheory.BigradedDG.Curved hiding assoc
open OAI.CategoryTheory.DG.SimplicialDGCat hiding entry
set_option backward.isDefEq.lazyProjDelta false
open OAI.CategoryTheory.DG.SimplicialCurvature.Resolution
attribute [local instance] DGCat.relativeDK

open Manifold.Gluing Set Function PhasedTangle FramedFamily
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}

open PortAction OAI.CategoryTheory.StrictBar SiteFunctors
universe u v

namespace SmallModels

abbrev bareDiagram := (SpatialAlgebra.reflect .bare).forget ⋙ SiteFunctors.base

variable (K : ChamberFamily)

abbrev pullbackIndices :=
  (WeightedSites.forget_trim (ExtendedSitePresheaf (ChamberFamily.inputPoints K))
      false).preservesSlots.toPreservesCuts

abbrev restriction := (DGCat.opInvolution.diagramInvolution (extendedSitePresheafFlop K)).forget ⋙
  (pullbackIndices K).pull DGCat

abbrev inclusion_tight := (includeSite (ChamberFamily.inputPoints K)).strictOnSlots.preservesSlots

abbrev inclusion := (inclusion_tight K).toPreservesCuts

abbrev forgetIndices :=
  (forgetWeights_inputIsos (ChamberFamily.inputPoints K)).preservesSlots.toPreservesCuts

abbrev forgetFunctor :=
  (Realization.forgetWeights (ChamberFamily.inputPoints
        K)).strictOnSlots.preservesSlots.toPreservesCuts

lemma match_project (G : BareEquivariantModels) :
    (inclusion K).pullObj (bareDiagram.obj G) =
      (SmallModels.forgetFunctor K).pullObj ((restrictBareEquivariant K).obj G).obj :=
  pull_same ((inclusion K).comp forgetSites) ((SmallModels.forgetFunctor K).comp
      (PortAction.project (ChamberFamily.inputPoints K)).strictOnSlots.preservesSlots.toPreservesCuts)
    (project_reweight ..).symm G.obj

variable {K} {G : BareEquivariantModels} {F : EquivariantActions K}
    (b : (restrictBareEquivariant K).obj G ⟶ (restrictActionsEquivariant K).obj F)

def bridge :
    (inclusion K).pullObj (bareDiagram.obj G) ⟶
      (forgetIndices K).pullObj ((restriction K).obj F) :=
  castTrans (((SmallModels.forgetFunctor K).pull DGCat).map b.hom)
    (match_project K G) rfl (fun x => b.hom.app ((Realization.forgetWeights _).totalMap.obj x))
      (fun _ => .rfl)

def bridges {I : Type u} [Category.{v} I] {G : I ⥤ BareEquivariantModels}
    {F : I ⥤ EquivariantActions K} (b : G ⋙ restrictBareEquivariant K ⟶
        F ⋙ restrictActionsEquivariant K) :
    (G ⋙ bareDiagram) ⋙ (inclusion K).pull DGCat ⟶
      (F ⋙ restriction K) ⋙ (forgetIndices K).pull DGCat where
  app i := bridge (b.app i)
  naturality _ _ f :=
    SplitDiagram.Hom.ext (funext fun z =>
      congrArg (fun j => j.hom.app ((Realization.forgetWeights _).totalMap.obj z)) (b.naturality f))

lemma bridge_we (w : WeakEq b.hom) : WeakEq (bridge b) :=
  fun x => w ((Realization.forgetWeights _).totalMap.obj x)

section
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {L : Type*} [Category* L] [HasProjections L]
    {i : CutInvolution J} {k : CutInvolution L} {A : J ⥤ L}
    (p : PreservesCuts A) (e : A ⋙ k.swap = i.swap ⋙ A)

lemma ray_matched
    (B : (DGCat.opInvolution.diagramInvolution k).EquivariantObj ⥤
        (DGCat.opInvolution.diagramInvolution i).EquivariantObj)
    (h : B = (DGCat.opInvolution.pullBetween i k p e).equivariantFunctor)
    (X : (DGCat.opInvolution.diagramInvolution k).EquivariantObj) (x : J) :
    Matched ((B.obj X).fixed.component x)
      (X.fixed.component (A.obj x)) := by
  subst B
  exact (Matched.of_eq (InvolutionData.Equivariant.component_pull p e X.fixed x)).trans
    (.post_eqToHom _ _)

end

lemma action_ray (G : BareEquivariantModels) (x : SiteLists (ChamberFamily.inputPoints K)) :
    Matched (((restrictBareEquivariant K).obj G).fixed.component x)
      (G.fixed.component ((PortAction.project (ChamberFamily.inputPoints K)).totalMap.obj x)) :=
  ray_matched (i := indexedSitePresheafFlop K) (PortAction.project
      (ChamberFamily.inputPoints K)).strictOnSlots.preservesSlots.toPreservesCuts
    (project_minus K) (restrictBareEquivariant K) rfl G x

lemma cant_ray (F : EquivariantActions K) (x : SiteLists (ChamberFamily.inputPoints K)) :
    Matched (((restrictActionsEquivariant K).obj F).fixed.component x)
      (F.fixed.component ((includeSites (ChamberFamily.inputPoints K)).totalMap.obj x)) :=
  ray_matched (i := indexedSitePresheafFlop K) (includeSites
      (ChamberFamily.inputPoints K)).strictOnSlots.preservesSlots.toPreservesCuts
    (includeSites_minus K) (restrictActionsEquivariant K) rfl F x

abbrev siteReflection (K : ChamberFamily) :=
  (indexedSitePresheafMinus K).strictOnSlots.preservesSlots.toPreservesCuts

abbrev actionReflection (K : ChamberFamily) :=
  (WeightedSites.mirrorIndex_trim (m := false) (extendedSitePresheafMinus K)
      (extendedSitePresheafMinus_preservesWiring K)).preservesSlots.toPreservesCuts

abbrev siteScaling (K : ChamberFamily) (k : ℝ) (h : 0 < k) :=
  (PortAction.reweight (.scale k h) (ChamberFamily.inputPoints
        K)).strictOnSlots.preservesSlots.toPreservesCuts

abbrev actionScaling (K : ChamberFamily) (k : ℝ) :=
  (WeightedSites.scaledMap_trim (ExtendedSitePresheaf (ChamberFamily.inputPoints K)) false
      k).preservesSlots.toPreservesCuts

section
variable (X : Resolution (bareDiagram.obj G)) (Y : Resolution ((restriction K).obj F))
    (w : PotentialIso ((Y.pull (forgetIndices K)).pre (bridge b)) (X.pull (inclusion K)))

include b w

lemma valid_of_segal (o : CoversChambers (ChamberFamily.inputPoints K))
    (h : Y.SegalResolution) (bw : WeakEq b.hom) (g : G.obj.Segal) :
    X.SegalResolution := by
  have := includeSite_equivalence _ o
  exact reflectsValidity (inclusion_tight K) X
    (w.preservesValidity ((h.pull _).pre ((g.pull forgetSites).pull (inclusion K)) (bridge_we b bw)))

def negative (o : CoversChambers (ChamberFamily.inputPoints K))
    (z : MapOver TwistComparison.opposite Y (Y.pull (actionReflection K)))
    (zm : ∀ y, z.base.app y = F.fixed.component y.context) :
    PotentialMorphism TwistComparison.opposite X (X.pull (siteFunctor SiteTransformation.minus))
      (SiteFunctors.reflect G.fixed) := by
  have := includeSite_equivalence _ o
  apply PotentialMorphism.cover (inclusion_tight K) (siteReflection K) (includeSite_minus K).symm
  intro v m
  refine PotentialMorphism.potentialIso ?_ w (w.pull (siteReflection K))
  refine PotentialMorphism.cross (p := forgetIndices K) (m := siteReflection K)
    (n := actionReflection K) (f := z.base)
    (forgetWeights_minus K).symm ⟨z, rfl⟩ ?_
  intro x
  let y := (forgetOnContexts (ChamberFamily.inputPoints K)).obj x
  let d := (Realization.forgetWeights (ChamberFamily.inputPoints K)).totalMap.obj x
  have l := (Matched.of_eq (zm y)).trans (cant_ray F d).symm
  have r := (action_ray G d).trans (m x).symm
  have e := Matched.map DGCat.opp (app_matched b.hom
    (congrArg (·.obj x) (reweight_minus Reweighting.collapse K).symm))
  have h := (InvolutionData.Equivariant.equivariant_component_iff ..).mp b.equivariant d
  have g := (Matched.of_eq h).trans (r.comp e)
  exact (((Matched.refl (b.hom.app d)).comp l).trans g).eq

omit w in
lemma bridge_match (x y : SiteLists (ChamberFamily.inputPoints K))
    (e : (Realization.forgetWeights (ChamberFamily.inputPoints K)).totalMap.obj x =
        (Realization.forgetWeights (ChamberFamily.inputPoints K)).totalMap.obj y) :
    Matched ((bridge b).app x) ((bridge b).app y) := by
  have hit (z) : Matched ((bridge b).app z)
      (b.hom.app ((Realization.forgetWeights (ChamberFamily.inputPoints K)).totalMap.obj z)) := .refl _
  exact (hit x).trans ((app_matched b.hom e).trans (hit y).symm)

omit b w in
lemma mapOnHomology {A B C D E : DGCat} {v : A ⟶ (𝟭 DGCat).obj C} {a : A ⟶ B}
    {z : B ⟶ (𝟭 DGCat).obj E} {f : C ⟶ D}
    (p : Matched v (𝟙 A)) (q : Matched z (𝟙 B)) (r : Matched f a) :
    HEq (a ≫ z) (v ≫ (𝟭 DGCat).map f) := by
  have l := ((Matched.refl a).comp q).trans (Matched.of_eq (comp_id a))
  have h := (p.comp r).trans (Matched.of_eq (id_comp a))
  exact (l.trans h.symm).eq

def extendScaling (o : CoversChambers (ChamberFamily.inputPoints K)) (k : ℝ) (h : 0 < k)
    (z : MapOver (TwistComparison.scale (SiteFunctors.turn k h)) Y (Y.pull (actionScaling K k)))
    (zm : ∀ y, z.base.app y = 𝟙 _) :
    PotentialMorphism (TwistComparison.scale (SiteFunctors.turn k h)) X
      (X.pull (siteFunctor (.reweighting (.scale k h)))) (reweightOver G.obj (.scale k h)) := by
  have := includeSite_equivalence _ o
  apply PotentialMorphism.cover (inclusion_tight K) (siteScaling K k h)
    (includeSite_reweighting (ChamberFamily.inputPoints K) (.scale k h)).symm
  intro v m
  refine PotentialMorphism.potentialIso ?_ w (w.pull (siteScaling K k h))
  refine PotentialMorphism.cross (p := forgetIndices K) (m := siteScaling K k h)
    (n := actionScaling K k) (f := z.base)
    (forgetWeights_scale (ChamberFamily.inputPoints K) k h).symm ⟨z, rfl⟩ ?_
  intro x
  let y := (forgetOnContexts (ChamberFamily.inputPoints K)).obj x
  refine mapOnHomology ?_ ?_ (bridge_match b _ _ (congrArg (·.obj x)
    (reduceHom_forgetWeights (ChamberFamily.inputPoints K) (.scale k h))))
  · exact (m x).trans (.refl _)
  · exact (Matched.of_eq (zm y)).trans (.refl _)

end
open ChangeChamber

def smallChambers : ChamberFamily where
  Index := Option (Manifold.Collars.ManifoldCodes.PieceCodes 2)
  chamber
    | none => Manifold.Collars.planeCylinder
    | some i => Manifold.Collars.ManifoldCodes.representative i

abbrev signedChambers := ChamberFamily.inputPoints smallChambers

abbrev boxIndex : signedChambers.Index := smallChambers.first none

lemma keyhole : CoversChambers signedChambers :=
  fun A => ⟨smallChambers.first (some (Manifold.Collars.ManifoldCodes.encodePiece A)),⟨Manifold.Collars.ManifoldCodes.collarEquiv A⟩⟩

def shrinkInsertions (s : Site Manifold.Collars.planeCylinder) {u : DecoratedTangle s.boundary}
    {ε : ℝ}
    (x : PortInsertions (Reweighting.collapse.site s) ε u) :
    PortInsertions s ε u :=
  fun i => ⟨(x i).op, ⟨(x i).localized.inside, (x i).localized.axis⟩, (x i).exact⟩

def portWeight (s : Site Manifold.Collars.planeCylinder) : ℕ → ℝ :=
  weightAt (EnumeratedSiteFamily.const (P := Topology.Prism.unit) s)

lemma charges (s : Site Manifold.Collars.planeCylinder) (i : s.ports) :
    portWeight s i = (s.port i).weight :=
  weightAt_fin (EnumeratedSiteFamily.const (P := Topology.Prism.unit) s) i

end SmallModels

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SimplicialCurvature
open OAI.CategoryTheory.BigradedDG.Curved hiding assoc
open OAI.CategoryTheory.DG.SimplicialDGCat hiding entry
set_option backward.isDefEq.lazyProjDelta false
open OAI.CategoryTheory.DG.SimplicialCurvature.Resolution
attribute [local instance] DGCat.relativeDK

open Manifold.Gluing Set Function PhasedTangle FramedFamily
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}

open PortAction OAI.CategoryTheory.StrictBar SiteFunctors
universe u v

namespace SmallModels

open PotentialConditions

lemma night {G : BareEquivariantModels} {F : EquivariantActions smallChambers}
    (b : (restrictBareEquivariant smallChambers).obj G ⟶
        (restrictActionsEquivariant smallChambers).obj F)
    (X : Resolution (bareDiagram.obj G)) (Y : Resolution ((restriction smallChambers).obj F))
    (w : PotentialIso ((Y.pull (forgetIndices smallChambers)).pre (bridge b))
        (X.pull (inclusion smallChambers)))
    (h : ∀ y, WeightedSites.Portless y → HasTrivialPotential (Y.diagram.obj y)) :
    TrivialWithoutPorts X := by
  intro x d
  obtain ⟨z, ⟨e⟩, p⟩ := includeSite_lift _ keyhole x
  let y := (forgetOnContexts signedChambers).obj z
  have := X.diagram.map_iso (Active.fromIso e.hom)
  exact ((h y (forgetWeights_dark _ z (p d))).map (w.iso z)).map
    (asIso (X.diagram.map (Active.fromIso e.hom)))

lemma registered {P Q : WithPotential} {A : DGCat} {j : A ⟶ P.cat}
    {a : A.Obj} {u : EndClass A a} (h : RepresentsCurvature P j u) (f : P ⟶ Q) :
    RepresentsCurvature Q (j ≫ f.hom) u :=
  (MapsClass.mapClass_comp j f.hom rfl rfl u).trans ((congrArg (mapClass f.hom rfl) h).trans
      (sends_cls _ _))

abbrev singletonSite (s : Site Manifold.Collars.planeCylinder) : SiteLists signedChambers :=
  singleColor (ConstantSite boxIndex s)

section
variable {G S : BareEquivariantModels} {F : EquivariantActions smallChambers}
    (b : (restrictBareEquivariant smallChambers).obj G ⟶
        (restrictActionsEquivariant smallChambers).obj F)
    (v : S ⟶ G) (s : Site Manifold.Collars.planeCylinder)

abbrev inducedMap : SiteComparison S.obj F.obj :=
  (((restrictBareEquivariant smallChambers).map v).hom ≫ b.hom)

abbrev underlyingInclusion :=
  comparisonAtSite (inducedMap b v) boxIndex (Reweighting.collapse.site s)

lemma through :
    embeddingAtSite v.hom s ≫ (bridge b).app (singletonSite s) = underlyingInclusion b v s :=
  _root_.CategoryTheory.Category.assoc (actualInclusion S.obj s.boundary)
    (SiteFunctors.base.map v.hom |>.app (corner s)) ((bridge b).app (singletonSite s))

variable
    (X : Resolution (bareDiagram.obj G)) (Y : Resolution ((restriction smallChambers).obj F))
    (w : PotentialIso ((Y.pull (forgetIndices smallChambers)).pre (bridge b))
        (X.pull (inclusion smallChambers)))

abbrev forgetSite (s : Site Manifold.Collars.planeCylinder) : SiteOperations signedChambers :=
  (forgetOnContexts signedChambers).obj (singletonSite s)

abbrev mapPotential (w : PotentialIso ((Y.pull (forgetIndices smallChambers)).pre (bridge b))
      (X.pull (inclusion smallChambers))) :
    realizePotential.obj (Y.diagram.obj (forgetSite s)) ⟶ realizePotential.obj
      (X.diagram.obj (corner s)) :=
  realizePotential.map (w.e.hom.app (singletonSite s))

lemma furled :
    ((bridge b).app (singletonSite s) ≫ Y.entry (forgetSite s)) ≫ (mapPotential b s X Y w).hom =
      X.entry (corner s) := by
  have e := w.entry (singletonSite s)
  rewrite [entry_pre] at e
  exact e

include w in
lemma measure {z : DecoratedTangle s.boundary}
    (u : EndClass (SpatialAlgebra.actual S.obj s.boundary).toCategory z)
    (h : RepresentsCurvature (realizePotential.obj (Y.diagram.obj (forgetSite s)))
        (underlyingInclusion b v s ≫ Y.entry (forgetSite s)) u) :
    RepresentsCurvature (realizePotential.obj (X.diagram.obj (corner s))) (embeddingAtSite v.hom s ≫
        X.entry (corner s)) u := by
  rewrite [← through] at h
  have e := registered h (mapPotential b s X Y w)
  rewrite [_root_.CategoryTheory.Category.assoc (embeddingAtSite ..), _root_.CategoryTheory.Category.assoc, furled] at e
  exact e

end

section
variable {G S : BareEquivariantModels} {F : EquivariantActions smallChambers}
    (b : (restrictBareEquivariant smallChambers).obj G ⟶
        (restrictActionsEquivariant smallChambers).obj F)
    (v : S ⟶ G) (a : StrandDot S.obj)
    (bar : Bar F.obj) (p : StrandClass F.obj)
    (X : Resolution (bareDiagram.obj G))

lemma resonate
    (w : PotentialIso (((SheetResolution.resolution bar p).pull (forgetIndices smallChambers)).pre
          (bridge b)) (X.pull (inclusion smallChambers)))
    (read : RealizesPortInsertions (inducedMap b v) a p) :
    CorrectOnDisk X a v.hom := by
  intro s z ε pos
  let s' := Reweighting.collapse.site s
  let pair := siteStrandPair boxIndex s'
  obtain ⟨u, n, h, e⟩ := read.agrees boxIndex s' z pos (portWeight s)
  have mark :=
    SheetResolution.represents_class bar p pair (siteComponent boxIndex s')
      (strandComponent boxIndex s') (portWeight s) _ n h
  have m :=
    RepresentsCurvature.pre mark (f := underlyingInclusion b v s) (v := u.weightedAction a
        (portWeight s)) ⟨rfl, e⟩
  exact ⟨_, shrinkInsertions s u, charges s,
    measure b v s X (SheetResolution.resolution bar p) w (u.weightedAction a (portWeight s)) m⟩

end

variable (amp : BarConstruction (ExtendedSitePresheaf signedChambers))

section
variable {G S : BareEquivariantModels} {F : EquivariantActions smallChambers}
    (b : (restrictBareEquivariant smallChambers).obj G ⟶
        (restrictActionsEquivariant smallChambers).obj F)
    (v : S ⟶ G) (a : StrandDot S.obj)
    (p : StrandClass F.obj) (t : AdmissibleInput F.obj)

def realizeAt (X : Resolution (bareDiagram.obj G))
    (w : PotentialIso (((SheetResolution.resolution (amp.bar t) p).pull
            (forgetIndices smallChambers)).pre (bridge b))
        (X.pull (inclusion smallChambers)))
    (g : G.obj.Segal) (f : F.obj.Segal)
    (we : WeakEq b.hom)
    (z : p.RespectsMirror p (extendedSitePresheafMinus smallChambers) F.fixed.hom)
    (read : RealizesPortInsertions (inducedMap b v) a p) :
    RealizesPotentials X G.fixed a v.hom := by
  let Y := SheetResolution.resolution (amp.bar t) p
  refine ⟨valid_of_segal b X Y w keyhole ?_ we g, ⟨?_, ?_⟩, ?_, resonate b v a _ p X w read⟩
  · exact SheetResolution.segalResolution (amp.bar t) p (f.pull (pullbackIndices smallChambers))
  · let r := extendedSitePresheafMinus smallChambers
    have h := extendedSitePresheafMinus_preservesWiring smallChambers
    let m := amp.mirror r h t t F.fixed.hom
    exact negative b X Y w keyhole (SheetResolution.oppositeMap p p r h m z) (fun _ => rfl)
  · intro k h
    exact extendScaling b X Y w keyhole k h
      (SheetResolution.scaleMap (amp.bar t) p (Units.mk0 k h.ne') (SiteFunctors.turn k h) (Units.val_inv_eq_inv_val _))
      (fun _ => rfl)
  · exact night b X Y w (fun y e =>
      ⟨SheetResolution.zeroAtVertex (amp.bar t) p y e, SheetResolution.isoTransitions (amp.bar t) p y e⟩)

end

section
variable {I : Type u} [Category.{v} I]
    (F : I ⥤ ActionDiagrams signedChambers) (p : ∀ i, StrandClass (F.obj i))
    (t : ∀ i, AdmissibleInput (F.obj i))
    (h : ∀ {i j : I} (f : i ⟶ j), (p i).Keeps (p j) (F.map f))

abbrev potentialModel (i : I) := SheetResolution.resolution (amp.bar (t i)) (p i)

def termFamily {i j : I} (f : i ⟶ j) :
    Map (potentialModel amp F p t i) (potentialModel amp F p t j) :=
  SheetResolution.map (p i) (p j) (amp.map (t i) (t j) (F.map f)) (h f)

lemma goes_by {i j : I} (f : i ⟶ j) (x : F.obj i ⟶ F.obj j) (e : F.map f = x) :
    ∃ k, termFamily amp F p t h f = SheetResolution.map (p i) (p j) (amp.map (t i) (t j) x) k :=
  by subst x; exact ⟨h f,rfl⟩

lemma termFamily_id (i : I) :
    termFamily amp F p t h (𝟙 i) = Map.id _ :=
  let ⟨k, d⟩ := goes_by amp F p t h _ _ (F.map_id i)
  d.trans (SheetResolution.map_id _ _ _ k)

lemma termFamily_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    termFamily amp F p t h (f ≫ g) = (termFamily amp F p t h f).comp (termFamily amp F p t h g) :=
  let ⟨l, d⟩ := goes_by amp F p t h _ _ (F.map_comp f g)
  d.trans (SheetResolution.map_comp _ _ _ _ (t i) (t j) (t k) _ _ (h f) (h g) l)

def potentialDiagram :
    PotentialDiagram (F ⋙ SheetResolution.restrictRead (ExtendedSitePresheaf signedChambers)) where
  E :=
    { obj i := (potentialModel amp F p t i).diagram
      map f := (termFamily amp F p t h f).diagramMap
      map_id i := congrArg Map.diagramMap (termFamily_id amp F p t h i)
      map_comp f g := congrArg Map.diagramMap (termFamily_comp amp F p t h f g) }
  i :=
    { app i := (potentialModel amp F p t i).vertexMap
      naturality _ _ f := SplitDiagram.Hom.ext (funext fun x => ((termFamily amp F p t h f).square x).symm) }

end

variable {S : BareEquivariantModels} {a : StrandDot S.obj}
    {I : Type u} [Category.{v} I]
    {G : I ⥤ BareEquivariantModels}
    {v : (CategoryTheory.Functor.const I).obj S ⟶ G}
    (hi : LiftedActionDiagram smallChambers S a G v)

include hi amp

def realizeDiagram (segal : ∀ i, (G.obj i).obj.Segal) :
    Σ X : PotentialDiagram (G ⋙ bareDiagram),
      ∀ i, RealizesPotentials (X.at' i) (G.obj i).fixed a (v.app i).hom := by
  let F :=
    hi.diagram ⋙ (DGCat.opInvolution.diagramInvolution
        (extendedSitePresheafFlop smallChambers)).forget
  have t : ∀ i, AdmissibleInput (F.obj i) := fun i => ⟨hi.sharp i, hi.liftingAxioms i⟩
  let Y := potentialDiagram amp F hi.functorLift t hi.keeps
  have := includeSite_equivalence _ keyhole
  obtain ⟨X, w⟩ :=
    PotentialDiagram.span (inclusion_tight smallChambers) (forgetIndices smallChambers)
      (bridges hi.lift) Y
  exact ⟨X, fun i => realizeAt amp (hi.lift.app i) (v.app i) a (hi.functorLift i) (t i) _
    (w i) (segal i) (hi.segal i) (hi.dk_lift i) (hi.equivariant i) (hi.reads i)⟩

end SmallModels

end

end OAI.Geometry.Skein.WeightedTangle.Realization

import OAI.CategoryTheory.DG.CompatibleRoofs

/-!
A common cover and vertical compatibility reduce agreement of comparison roofs for surface diagrams
to agreement on disks.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.Skein.DiskDescent

open _root_.CategoryTheory Category OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing PhasedTangle
  Cylinder OAI.CategoryTheory.DG.RoofComparison
attribute [local instance] DGCat.relativeDK

open OAI.CategoryTheory.BigradedDG.Morita.SequentialFiltration

variable {I D : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {F : GlobalDiagram h} {d : D → I}
  {e : RoofPair (InducedDiagram Y F)}

lemma agrees_retractionRelated (s : IsLocal F) {x : DiskDensity.Envelope h Y}
    (c : e.VerticalIsoCompatible x.underlying)
    (d d' : e.RelatedPair x.underlying) (g : DiskDensity.RetractionRelated
        (x := x) d.commonObj d'.commonObj) :
    RoofPair.CompatibleIso d d' := by
  obtain ⟨z, a, b, b', k, az, ab, ab', bk, bk'⟩ := g
  obtain ⟨m, rfl⟩ := e.commonObj_surj z.underlying k
  have w : WeakEq ((InducedDiagram Y F).activeCat.map a) :=
    (DiskDensity.stable_evalDiagram s.labelledDiagram.prismLocal).cocart ((Grothendieck.activeCatCocart_iff _ _).mpr az)
  exact ((c.compatibleIso (((RoofPair.RelatedPair.commonObj_map m b.active).trans bk).symm)).trans
    (RoofPair.CompatibleIso.retractions a b b' ab ab' w c m)).trans
    (c.compatibleIso ((RoofPair.RelatedPair.commonObj_map m b'.active).trans bk'))

lemma from_disk (s : IsLocal F) (r : DiskDensity.SurjectiveOnMarks h Y d) (x : SurfaceContexts h Y)
    (v : x.base = .op Topology.Prism.unit) (c : e.VerticalIsoCompatible x) (m : e.RelatedPair x) :
    ∃ (y : SurfaceContexts h (Y ∘ d)) (n : e.RelatedPair ((DiskDensity.mapContexts h Y d).obj y))
      (f : (DiskDensity.mapContexts h Y d).obj y ⟶ x) (a : Active f),
        RoofPair.CompatibleIso (RoofPair.RelatedPair.map n a) m := by
  let X : DiskDensity.Envelope h Y := ⟨x⟩
  obtain ⟨y, f, k, _, g⟩ := r X v m.commonObj
  obtain ⟨n, rfl⟩ := e.commonObj_surj ((DiskDensity.mapContexts h Y d).obj y.underlying) k
  refine ⟨y.underlying, n, f.underlying, f.active, RoofPair.CompatibleIso.eqvGen c
      (agrees_retractionRelated s (x := X) c) ?_⟩
  rw [RoofPair.RelatedPair.commonObj_map]
  exact g

def baseRestriction (y : LaunchedContexts h Y) :
    OrderedContext (IndexedBoundary h .spaced Y (.op Topology.Prism.unit)) :=
  ⟨⟨_, fun i => LabeledBoundary.into _ _ (y.fiber.obj.color i)⟩, trivial⟩

def baseInclusion (y : LaunchedContexts h Y) :
    (⟨⟨_, baseRestriction y⟩⟩ : DiskDensity.Envelope h Y) ⟶ ⟨inclusion.obj y⟩ :=
  Grothendieck.activeCatLift (DiskDensity.contextDiagram h Y) (Topology.Prism.const y.base.unop
      (Topology.Prism.point Topology.Prism.unit)).op (baseRestriction y)

lemma baseInclusion_we (y : LaunchedContexts h Y) (G : DiskDensity.Envelope h Y ⥤ DGCat)
    (k : (DiskDensity.envelopeResolution h Y).IsLocal G) :
    WeakEq (G.map (baseInclusion y)) :=
  Grothendieck.localAt_unit ((Grothendieck.isLocal_activeCat (DiskDensity.contextDiagram h Y) _).mp
      k) ⟨baseRestriction y⟩
    (Topology.Prism.const y.base.unop (Topology.Prism.point Topology.Prism.unit)).op

abbrev diskRestriction (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) (d : D → I) :=
  (DiskDensity.trim_mapContexts h Y d).preservesSlots.toPreservesCuts

def LiesOverPoint (x : SurfaceContexts h Y) : Prop :=
  ∃ z : DiskDensity.Envelope h Y, z.underlying.base = .op Topology.Prism.unit ∧
    ∃ f : z ⟶ ⟨x⟩, ∀ G : DiskDensity.Envelope h Y ⥤ DGCat,
      (DiskDensity.envelopeResolution h Y).IsLocal G → WeakEq (G.map f)

variable {K : Type} [SmallCategory K] [HasProjections K] {U : K ⥤ SurfaceContexts h Y}

lemma invertsCospan (t : PreservesCuts U) (g : ∀ y, LiesOverPoint (U.obj y)) [ExtendsLeft DGCat]
    [PointwiseConservative DGCat] [Finality DGCat] [Saturated DGCat]
    (s : IsLocal F) (k : PrismExtension DGCat (diskRestriction h Y d)
        (DiskDensity.envelopeResolution h Y))
    (r : DiskDensity.DetectsIsomorphisms h Y d (labelledDiagram F)) :
    k.funnel.InvertsCospan (t.pull DGCat) (InducedDiagram Y F) := by
  have v : (DiskDensity.envelopeResolution h Y).IsLocal (InducedDiagram Y F).activeCat :=
    DiskDensity.here_evalDiagram s.labelledDiagram.prismLocal
  refine k.recovered_pull t v fun y => ?_
  obtain ⟨z, d, f, kf⟩ := g y
  apply k.recoveredAt_along f kf
  apply k.recoveredAt v
  intro G a t b i
  exact r a t b i _ d

lemma nullaryInitial : (diskRestriction h Y d).NullaryInitial :=
  ((IndexedBoundary.relabel h .spaced Y d).nullaryInitial_ordered_iff _).mpr
    (HomotopyInitial.left_adjoint _)

/-- Runs persist along transit. -/
lemma AgreesOnDisks.pull {W : SplitDiagram (SurfaceContexts h Y) DGCat} {e : RoofPair W}
    (r : AgreesOnDisks e) (d : D → I) :
    AgreesOnDisks (e.pull (diskRestriction h Y d)) where
  concord x := r.concord ((IndexedBoundary.relabel _ _ Y d).send _ x)
  current x := r.current ((IndexedBoundary.relabel _ _ Y d).send _ x)

lemma is_singleton (x : SurfaceContexts h Y) {p : Topology.Prismᵒᵖ}
    (v : x.base = p) (l : x.fiber.obj.len = 1) :
    ∃ a : IndexedBoundary h .spaced Y p, x = DiskDescent.singleton a := by
  obtain ⟨q, ⟨⟨n, z⟩, _⟩⟩ := x
  change n = _ at l; subst n
  change q = p at v; subst q
  have := (show z = fun _ => z 0 from funext fun i => congrArg z (Subsingleton.elim _ _))
  exact ⟨z 0, congrArg (fun z' => (⟨p, ⟨⟨1, z'⟩, trivial⟩⟩ : SurfaceContexts h Y)) this⟩

lemma AgreesOnDisks.verticalIsoCompatible {W : SplitDiagram (SurfaceContexts h Y) DGCat}
    {e : RoofPair W} (r : AgreesOnDisks e)
    (x : SurfaceContexts h Y) (v : x.base = .op Topology.Prism.unit) (l : x.fiber.obj.len = 1) :
    e.VerticalIsoCompatible x := by
  obtain ⟨a, rfl⟩ := is_singleton x v l
  exact (r.concord a).verticalIsoCompatible

def Descent (W : SplitDiagram (SurfaceContexts h Y) DGCat) :=
  ∀ e : RoofPair W, AgreesOnDisks e → e.EqualEverywhere

def DiagramDescent (Y : I → Manifold.Collars.OrientedManifold 2) (F : GlobalDiagram h) : Prop :=
  Descent (InducedDiagram Y F)

private lemma pull_join {J K L : Type*} [SmallCategory J] [SmallCategory K]
    [Category L] [HasProjections J] [HasProjections K] [HasProjections L]
    {a : J ⥤ K} {b : K ⥤ L} {c : J ⥤ L} (s : PreservesCuts a) (t : PreservesCuts b)
    (u : PreservesCuts c) (W : SplitDiagram L DGCat) (e : a ⋙ b = c) :
    s.pullObj (t.pullObj W) = u.pullObj W := by subst c; rfl

lemma pull_InducedDiagram (d : D → I) (F : GlobalDiagram h) :
    (diskRestriction h Y d).pullObj (InducedDiagram Y F) = InducedDiagram (Y ∘ d) F :=
  pull_join _ (IndexedBoundary.directOperationFunctor_tight h Y).toPreservesCuts
    (IndexedBoundary.directOperationFunctor_tight h (Y ∘ d)).toPreservesCuts (labelledDiagram F)
    (DiskDensity.mapContexts_directOperationFunctor _ _ _)

open Limits
variable [HasColimitsOfSize.{0, 0} DGCat] [HasLimitsOfSize.{0, 0} DGCat]
  [HasCofFactorization DGCat] [MatchingAcyclicity DGCat] [CofCategory DGCat] [LeftProper DGCat]
    [CofibrantUnit DGCat]
  [HasLocalPresheafModels DGCat]

theorem DiagramDescent.comparison_eq (u : DiagramDescent DiskDensity.Disks F)
    (s : IsLocal F) (r : RespectsDiskTests F) (v : DiskDensity.Density)
    (l : ContainsDisks Y) (z : AgreesOnDisks e)
    (t : PreservesCuts U) (a : ∀ y, LiesOverPoint (U.obj y))
    {ι : Type*} (x : ι → K)
    (b : ∀ i, (U.obj (x i)).base = .op Topology.Prism.unit)
    (c : ∀ i, e.VerticalIsoCompatible (U.obj (x i)))
    (n : ∀ i, (e.pull t).RelatedPair (x i)) :
    ((e.pull t).upperFraction n).toHomotopy = ((e.pull t).lowerFraction n).toHomotopy := by
  obtain ⟨d, j⟩ := l
  have g : DiskDensity.CoversDisks (Y ∘ d) := j.symm ▸ DiskDensity.Disks.coversDisks
  let k :=
    (Grothendieck.splitPrismAction (DiskDensity.contextDiagram h Y)).reflectionOfNullaryInitial
    (DiskDensity.trim_mapContexts h Y d).preservesSlots nullaryInitial
    (OrderedTotalContext.asphericNullary _) (OrderedTotalContext.asphericNullary _)
  refine (RoofPair.equalAt_iff _ n).mp
    (RoofPair.from_derivedRetraction (diskRestriction h Y d) t k.funnel ?_ ?_ n ?_)
  · unfold DiagramDescent at u
    rw [← j, ← pull_InducedDiagram] at u
    exact u _ (z.pull d)
  · exact invertsCospan t a s k (v.detectsIsomorphisms _ _ g _ s.labelledDiagram.prismLocal
        (r.labelledDiagram s))
  · intro i
    exact from_disk s (v.surjectiveOnMarks _ _ _ g) (U.obj (x i)) (b i) (c i) (n i)

theorem DiagramDescent.singletonDescent (u : DiagramDescent DiskDensity.Disks F)
    (s : IsLocal F) (r : RespectsDiskTests F) (v : DiskDensity.Density) :
    SingletonDescent F := by
  intro I Y g e z ι x b l
  exact u.comparison_eq s r v g z inclusionMap (fun y => ⟨_, rfl, baseInclusion y,
        baseInclusion_we y⟩)
    x b (fun i => z.verticalIsoCompatible _ (b i) (l i))

theorem DiagramDescent.vertexDescent (u : DiagramDescent DiskDensity.Disks F)
    (s : IsLocal F) (r : RespectsDiskTests F) (v : DiskDensity.Density)
    (c : ∀ {I : Type} (Y : I → Manifold.Collars.OrientedManifold 2), ContainsDisks Y →
      ∀ e : RoofPair (InducedDiagram Y F), AgreesOnDisks e → ∀ x, e.VerticalIsoCompatible x) :
    VertexDescent F := by
  intro I Y g e z K _ _ U t b ι x
  exact u.comparison_eq s r v g z t (fun y => ⟨_, b y, 𝟙 _, fun G _ => WeakEq.iso _⟩)
    x (fun _ => b _) (fun _ => c _ g e z _)

end Geometry.Skein.DiskDescent
end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.Skein.DiskDescent
open _root_.CategoryTheory Category OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing PhasedTangle
  Cylinder OAI.CategoryTheory.DG.RoofComparison
attribute [local instance] DGCat.relativeDK

variable {J K : Type} [SmallCategory J] [SmallCategory K] {U : J ⥤ K}

namespace CommaContraction

open _root_.CategoryTheory.Functor
variable {C : Type*} [Category C] [Relative C]

section
variable {X : J ⥤ C} {a b : K ⥤ J}

private theorem via (f : a ⟶ b) {y : C} (p : DerivedHom X ((const J).obj y)) :
    res a p = ho (whiskerRight f X) ≫ res b p := by
  have e : whiskerRight f ((const J).obj y) = 𝟙 ((const K).obj y) := rfl
  erw [← res_natural, e, ho_id, comp_id]

private theorem back (f : a ⟶ b) {y : C} {p q : DerivedHom X ((const J).obj y)}
    (e : res b p = res b q) : res a p = res a q := by
  rw [via f p, via f q, e]

private theorem forward (f : a ⟶ b) {y : C} {p q : DerivedHom X ((const J).obj y)}
    (w : WeakEq (whiskerRight f X)) (e : res a p = res a q) :
    res b p = res b q := by
  have := w.isIso
  rw [← cancel_epi (ho (whiskerRight f X)), ← via, ← via, e]

private theorem sight {i : J} (f : a ⟶ (const K).obj i) {y : C}
    {p q : DerivedHom X ((const J).obj y)}
    (e : hoEval i p = hoEval i q) : res a p = res a q := by
  have h : ho (whiskerPoint f ((const J).obj y)) = 𝟙 _ := ho_id _
  rw [← comp_id (res a p), ← comp_id (res a q), ← h,
      whiskerPoint_natural, whiskerPoint_natural, e]

end

variable {y : K} (r : CommaContraction U y)
variable (Y : K ⥤ C)

include r

theorem detect {z : C} {p q : DerivedHom (CostructuredArrow.proj U y ⋙ U ⋙ Y) ((const _).obj z)}
    (e : hoEval r.root p = hoEval r.root q) : p = q := by
  rw [← res_id p, ← res_id q]
  refine back r.go (forward r.cut ?_ (sight r.close e))
  intro w
  have := r.sharp w
  exact WeakEq.iso (Y.map (U.map (r.cut.app w).left))

theorem cocone {z : C}
    (p : DerivedHom (CostructuredArrow.proj U y ⋙ U ⋙ Y) ((const _).obj z))
    (w : IsIso (hoEval r.root p)) : IsHocolim p where
  exists_desc q := ⟨inv (hoEval r.root p) ≫ hoEval r.root q, r.detect Y (by
    erw [HoAction.comp, hoEval_hoConst, IsIso.hom_inv_id_assoc])⟩
  ext h := by
    have e := congrArg (hoEval r.root).map h
    erw [HoAction.comp, HoAction.comp, hoEval_hoConst, hoEval_hoConst, cancel_epi] at e
    exact e

theorem tip : IsHocolim (leftAt U (Y := Y) (𝟙 _) y) := by
  refine r.cocone Y _ ?_
  have := r.iso
  rw [hoEval_leftAt, HoAction.id, id_comp]
  exact (WeakEq.iso _).isIso

end CommaContraction

namespace ConnectedCover

open OAI.CategoryTheory.DG.ActiveCat OAI.CategoryTheory.DG.SplitExtension.Initial

variable [HasProjections J] [HasProjections K] (p : ConnectedCover U)

lemma nullary_onto : Function.Surjective p.nullary.obj := by
  rintro ⟨⟨y⟩, h⟩
  obtain ⟨x, rfl⟩ := p.onto y
  exact ⟨⟨⟨x⟩, ⟨fun i => h.false (p.slots.choose x i)⟩⟩, rfl⟩

lemma nullary_equivalence : p.nullary.IsEquivalence where
  faithful := ⟨fun {x _ _ _} e => ObjectProperty.hom_ext _
    (ActiveCat.Hom.ext ((p.blank_fullyFaithful _ _ x.property).injective
      (congrArg (fun f => f.hom.underlying) e)))⟩
  full := ⟨by
    intro x y f
    obtain ⟨g, e⟩ := (p.blank_fullyFaithful _ _ x.property).surjective f.hom.underlying
    exact ⟨SplitExtension.Initial.homMk g, ObjectProperty.hom_ext _ (ActiveCat.Hom.ext e)⟩⟩
  essSurj := CategoryTheory.Functor.essSurj_of_surj p.nullary_onto

lemma nullaryInitial : p.toPreservesCuts.NullaryInitial := by
  have := p.nullary_equivalence
  exact HomotopyInitial.left_adjoint p.nullary

open OAI.CategoryTheory.DG.NullaryOver

def nullaryOver (x : J) : NullaryOver x ⥤ NullaryOver (U.obj x) where
  obj b := NullaryOver.mk (p.nullary.obj b.left) (U.map b.arrow)
  map f := link (U.map (NullaryOver.underlying f))
    ((U.map_comp _ _).symm.trans (congrArg U.map (underlying_arrow f)))
  map_id _ := NullaryOver.ext (U.map_id _)
  map_comp _ _ := NullaryOver.ext (U.map_comp _ _)

lemma nullaryOver_equivalence (x : J) : (p.nullaryOver x).IsEquivalence where
  faithful := ⟨fun {a _ _ _} e => NullaryOver.ext
    ((p.blank_fullyFaithful _ _ a.left.property).injective (congrArg NullaryOver.underlying e))⟩
  full := ⟨by
    intro a b f
    obtain ⟨g, e⟩ :=
      (p.blank_fullyFaithful a.src b.src a.left.property).surjective (NullaryOver.underlying f)
    refine ⟨link g ?_, NullaryOver.ext e⟩
    apply (p.blank_fullyFaithful _ _ a.left.property).injective
    rw [U.map_comp, e]
    exact underlying_arrow f⟩
  essSurj := CategoryTheory.Functor.essSurj_of_surj (by
    intro a
    obtain ⟨c, f, rfl⟩ := CostructuredArrow.mk_surjective a
    obtain ⟨b, rfl⟩ := p.nullary_onto c
    obtain ⟨g, e⟩ := (p.blank_fullyFaithful _ _ b.property).surjective f.underlying
    exact ⟨NullaryOver.mk b g,
      congrArg (CostructuredArrow.mk (Y := p.nullary.obj b)) (ActiveCat.Hom.ext e)⟩)

include p

lemma asphericNullary (h : AsphericNullary K) : AsphericNullary J := by
  intro x
  have := p.nullaryOver_equivalence x
  exact (h (U.obj x)).of_equivalence (p.nullaryOver x).asEquivalence

open Limits
variable [HasColimitsOfSize.{0, 0} DGCat] [HasLimitsOfSize.{0, 0} DGCat]
  [HasCofFactorization DGCat] [MatchingAcyclicity DGCat] [CofCategory DGCat] [LeftProper DGCat]
    [CofibrantUnit DGCat]
  [HasLocalPresheafModels DGCat]

theorem equalEverywhere (h : AsphericNullary K) {W : SplitDiagram K DGCat} {e : RoofPair W}
    (m : (e.pull p.toPreservesCuts).EqualEverywhere) : e.EqualEverywhere := by
  let k :=
    (SplitPrismAction.constant K).reflectionOfNullaryInitial p.toPreservesSlots p.nullaryInitial
      (p.asphericNullary h) h
  apply RoofPair.equalEverywhere_of_surj p.toPreservesCuts k.funnel m _ p.onto
  exact k.recovered_reflectedLan ((PrismAction.reflectedLan_trivialAction _).mpr
    ((isLan_iff _ _).mpr (fun y => (p.contraction y).tip W.activeCat)))

end ConnectedCover

end Geometry.Skein.DiskDescent

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Geometry.Skein.DiskDescent

open _root_.CategoryTheory OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing PhasedTangle Cylinder
  OAI.CategoryTheory.DG.RoofComparison
attribute [local instance] DGCat.relativeDK

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {F : GlobalDiagram h}

def IsSingletonAtPoint (x : SurfaceContexts h Y) : Prop :=
  ∃ a : IndexedBoundary h .spaced Y (.op Topology.Prism.unit), Y a.i = Manifold.Collars.planeDisk ∧
    DiskDescent.singleton a = x

open Limits
variable [HasColimitsOfSize.{0, 0} DGCat] [HasLimitsOfSize.{0, 0} DGCat]
  [HasCofFactorization DGCat] [MatchingAcyclicity DGCat] [CofCategory DGCat] [LeftProper DGCat]
    [CofibrantUnit DGCat]
  [HasLocalPresheafModels DGCat]

theorem DiagramDescent.criterion (lift : StrictLiftContractibility)
    (k : CommonRouteCover h Y)
    (icy : (InducedDiagram Y F).named.Strong)
    (fine : (k.connectedCover.pullObj (InducedDiagram Y F).named).CoherentUnary)
    (shade : RoofPair.DetectsIdentity (InducedDiagram Y F).named IsSingletonAtPoint)
    (calm : ∀ e : RoofPair (InducedDiagram Y F), AgreesOnDisks e → ∀ x, e.VerticalIsoCompatible x) :
    DiagramDescent Y F := by
  intro e r
  refine k.connectedCover.equalEverywhere (OrderedTotalContext.asphericNullary _)
    (e.equalEverywhere_pull _ shade ?_ (calm e r)
    (lift (k.connectedCover.asphericNullary (OrderedTotalContext.asphericNullary _)) _ (icy.pull _) fine))
  rintro _ ⟨a, p, rfl⟩
  exact r.current a p

end Geometry.Skein.DiskDescent
end

end OAI

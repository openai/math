import OAI.CategoryTheory.BigradedDG.Morita.BasepointAlgebra
import OAI.CategoryTheory.BigradedDG.Morita.DegreeSupport
import OAI.CategoryTheory.DG.DGModule.Generators
import OAI.CategoryTheory.DG.KernelCorrespondence.Basic
import OAI.CategoryTheory.DG.ProjectorLift.Factorization
import OAI.Geometry.ExoticSphere.EasternComparison.MarkedActions
import OAI.Geometry.ExoticSphere.EasternComparison.RestrictingMarks
import OAI.Geometry.ExoticSphere.Excision.PointedSquares

/-!
Compatible pointed kernel classes realize the comparison square after restriction and composition.
-/

namespace OAI.Geometry.ExoticSphere
open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

open Category MonoidalCategory
open OAI.CategoryTheory.DG.DGModule hiding assoc
open OAI.CategoryTheory.DG.Transposition OAI.CategoryTheory.DG.MarkedRestriction

def EvaluationReflectsIso : Prop :=
  ∀ {A : AlgebraDiagram Unit DGCat} {X Y : ModuleDiagram A} {P Q : SegalKernel X Y}
    (f : P ⟶ Q), IsIso ((SegalKernel.bare X Y ()).map f) → IsIso f

private lemma res_iff {A B : DGCat} (s : A ⟶ B) (hs : WeakEq s)
    {F G : DGModule B} (d : DerivedHom F G) :
    IsIso (derivedRestrict s d) ↔ IsIso d := by
  change IsIso ((derivedRestrict s).functor.map d) ↔ _
  have := (DGCat.splitGenerates_iff _).mp hs.2
  exact ⟨fun _ => isIso_of_reflects_iso d (derivedRestrict s).functor,
    fun _ => (derivedRestrict s).functor.map_isIso d⟩

variable {V : Type} {v : V} {A : AlgebraDiagram V DGCat}
  {X Y : PointedAction A v} {e : V → ℤ}

namespace MarkedPairing

variable (T : MarkedPairing e X Y)

lemma shiftedRestriction_isIso_iff {E E' : DGModule T.target} (d : DerivedHom E E') :
    IsIso ((T.pairingData.shiftedRestriction v).map d) ↔
      IsIso ((SegalKernel.bare Y.moduleDiagram X.moduleDiagram v).map
          (T.solution.theta.map d)) := by
  rw [←res_iff (T.pairingData.split.atVertex v) (T.solution.hypotheses.split _)]
  change _ ↔ IsIso ((T.solution.theta ⋙ T.pairingData.restrictKernel v).map d)
  rw [← isIso_comp_left_iff (f := (T.solution.evalIso v).hom.app _),
    ← (T.solution.evalIso v).hom.naturality, isIso_comp_right_iff]

lemma shiftedRestriction_isIso {A : AlgebraDiagram Unit DGCat} {X Y : PointedAction A ()}
    {e : Unit → ℤ} (T : MarkedPairing e X Y)
    (k : EvaluationReflectsIso)
    {E E' : DGModule T.target} (d : DerivedHom E E') :
    IsIso ((T.pairingData.shiftedRestriction ()).map d) ↔ IsIso d := by
  refine ⟨fun h => ?_, fun _ => (T.pairingData.shiftedRestriction ()).map_isIso d⟩
  have := k _ ((T.shiftedRestriction_isIso_iff d).mp h)
  exact isIso_of_reflects_iso d T.solution.theta

end MarkedPairing

namespace PointedAction

abbrev restrictPoint (X : PointedAction A v) :
    PointedAction (RestrictPoint.restrictedAlgebra A v) () :=
  ⟨RestrictPoint.restrictedModuleDiagram X.moduleDiagram v, X.basepoint⟩

abbrev moduleInclusion (X : PointedAction A v) :
    ModuleDiagram.Map (RestrictPoint.algebraInclusion A v) X.restrictPoint.moduleDiagram
      X.moduleDiagram :=
  RestrictPoint.moduleInclusion X.moduleDiagram v

end PointedAction

abbrev MarkedPairing.RestrictedPairing (_T : MarkedPairing e X Y) :=
  MarkedPairing (e ∘ constantAt v) X.restrictPoint Y.restrictPoint

structure Comparison (T : MarkedPairing e X Y) (T' : T.RestrictedPairing) where
  targetMap : T'.target ⟶ T.target
  change : Change targetMap X.moduleInclusion Y.moduleInclusion T'.pairingData T.pairingData
  translation : ChangeEquiv change T'.solution T.solution
  pairObj : (change.moduleMap.atVertex ()).obj T'.sourceObj = T.sourceObj
  targetObj_eq : targetMap.obj T'.targetObj = T.targetObj

namespace MarkedKernel

abbrev SegalKernel (X Y : PointedAction A v) :=
  CategoryTheory.DG.SegalKernel Y.moduleDiagram X.moduleDiagram

abbrev markedComponent (P : MarkedKernel X Y) :
    SegalKernel.VertexClass P.segalKernel v Y.basepoint X.basepoint := P.mark.val

abbrev RestrictionMap (P' : MarkedKernel.SegalKernel X.restrictPoint Y.restrictPoint)
    (P : MarkedKernel.SegalKernel X Y) :=
  SegalKernel.MapOver Y.moduleInclusion X.moduleInclusion P' P

def CompatibleRestriction (P' : MarkedKernel X.restrictPoint Y.restrictPoint)
    (P : MarkedKernel X Y) :
    Prop :=
  ∃ t : RestrictionMap P'.segalKernel P.segalKernel, IsIso (t.atVertex ()) ∧
    SegalKernel.MapOver.mapVertexClass t P'.markedComponent = P.markedComponent

lemma CompatibleRestriction.moduleClass_eq {P' : MarkedKernel X.restrictPoint Y.restrictPoint}
    {P : MarkedKernel X Y}
    (h : P'.CompatibleRestriction P) :
    P'.moduleClass = P.moduleClass := by
  obtain ⟨t, k, m⟩ := h
  let r := pointedMap (RestrictPoint.pair X.moduleDiagram Y.moduleDiagram v |>.atVertex ())
    (i := Y.pairObj X) (j := Y.pairObj X) rfl
  have p : P'.moduleClass = r.kernel ≫ᶜ P.moduleClass :=
    markedClass_across rfl |>.mpr ⟨t.atVertex (), k, m⟩
  have r_eq : r = PointedFunctor.unit (Y.pointedTensor X) :=
    (PointedFunctor.strict_congr (k := rfl) (RestrictPoint.pair_bare X.moduleDiagram Y.moduleDiagram v)).trans
      (PointedFunctor.strict_id _)
  rw [p, r_eq, PointedFunctor.kernel_unit]
  exact KernelClass.unit_compose P.moduleClass

end MarkedKernel

namespace Comparison
open MarkedKernel
variable {T : MarkedPairing e X Y} {T' : T.RestrictedPairing}
  (w : Comparison T T')

abbrev pointedMap := EasternComparison.pointedMap w.targetMap w.targetObj_eq

def CompatibleClasses (L' : RepresentedKernel T') (L : RepresentedKernel T) : Prop :=
  L'.moduleClass = w.pointedMap.kernel ≫ᶜ L.moduleClass

variable (L' : RepresentedKernel T') (L : RepresentedKernel T)

def homEquiv :
    DerivedHom L'.moduleObj (DGModule.restrict w.targetMap L.moduleObj) ≃
      RestrictionMap L'.kernel.segalKernel L.kernel.segalKernel :=
  w.translation.cells.trans (SegalKernel.MapOver.viaIso L'.comparison L.comparison)

lemma homEquiv_eq (g : DerivedHom L'.moduleObj (DGModule.restrict w.targetMap L.moduleObj)) :
    w.homEquiv L' L g =
      ((w.translation.cells g).onRight L.comparison.hom).onLeft L'.comparison.inv := rfl

private lemma left {P Q : MarkedKernel.SegalKernel X.restrictPoint Y.restrictPoint}
    {R : MarkedKernel.SegalKernel X Y}
    (t : RestrictionMap Q R) (u : P ⟶ Q) :
    w.change.atRestrictKernel (t.onLeft u) () =
      (T'.pairingData.restrictKernel ()).map u ≫ w.change.atRestrictKernel t () := by
  unfold Change.atRestrictKernel SegalKernel.MapOver.onLeft ModuleRep.DerivedMap.atVertex
  rw [ModuleRep.DerivedMap.before_app, square_pre]
  rfl

private lemma right {P : MarkedKernel.SegalKernel X.restrictPoint Y.restrictPoint}
    {Q R : MarkedKernel.SegalKernel X Y}
    (t : RestrictionMap P Q) (u : Q ⟶ R) :
    w.change.atRestrictKernel (t.onRight u) () = w.change.atRestrictKernel t () ≫
      derivedRestrict (w.change.moduleMap.atVertex ()) ((T.pairingData.restrictKernel v).map
          u) := by
  unfold Change.atRestrictKernel SegalKernel.MapOver.onRight ModuleRep.DerivedMap.atVertex
  rw [ModuleRep.DerivedMap.after_app]
  exact square_post _ (t.atVertex ()) ((SegalKernel.bare _ _ _).map u)

lemma law (g : DerivedHom L'.moduleObj (DGModule.restrict w.targetMap L.moduleObj)) :
    (T'.pairingMap L'.comparison).hom ≫ w.change.atShiftedRestriction g () =
      w.change.atRestrictKernel (w.homEquiv L' L g) () ≫
        derivedRestrict (w.change.moduleMap.atVertex ()) (T.pairingMap L.comparison).hom := by
  rw [homEquiv_eq, Comparison.left, Comparison.right, _root_.CategoryTheory.Category.assoc,
      _root_.CategoryTheory.Category.assoc, ←(derivedRestrict _).comp]
  have h : (T.pairingData.restrictKernel v).map L.comparison.hom ≫ (T.pairingMap L.comparison).hom =
      (T.solution.beta v L.moduleObj).hom :=
    ((T.pairingData.restrictKernel v).mapIso L.comparison).hom_inv_id_assoc _
  rw [h]
  change ((T'.pairingData.restrictKernel ()).map L'.comparison.inv ≫
    (T'.solution.beta () L'.moduleObj).hom) ≫ _ = _
  rw [_root_.CategoryTheory.Category.assoc, w.translation.beta]

lemma reflectsIso (g : DerivedHom L'.moduleObj (DGModule.restrict w.targetMap L.moduleObj)) :
    mapOver g w.targetObj_eq L'.moduleMark.val = L.moduleMark.val ↔
      SegalKernel.MapOver.mapVertexClass (w.homEquiv L' L g) L'.kernel.markedComponent =
        L.kernel.markedComponent := by
  have p : mapOver g w.targetObj_eq L'.moduleMark.val =
      (T.evaluationIso L.comparison).grassmann (SegalKernel.MapOver.mapVertexClass (w.homEquiv L' L g) L'.kernel.markedComponent) :=
    componentAt_square (T'.pairingMap L'.comparison) (T.pairingMap L.comparison)
      (w.change.preservesShift ()) (w.change.split_square ()) (w.change.cocone.leg ())
      ((w.homEquiv L' L g).atVertex ()) g (w.law L' L g)
      w.pairObj rfl w.targetObj_eq T'.splits T'.joins T.splits T.joins L'.kernel.markedComponent
  rw [p]
  exact ((T.evaluationIso L.comparison).grassmann_bij.mpr (T.evaluationIso_bijective L.comparison)).1.eq_iff

private lemma isIso_atScreen (g : DerivedHom L'.moduleObj
      (DGModule.restrict w.targetMap L.moduleObj)) (k : EvaluationReflectsIso) :
    IsIso (w.change.atShiftedRestriction g ()) ↔ IsIso g := by
  unfold Change.atShiftedRestriction
  have p := w.change.cocone.restrictionMap_pre w.change.preservesShift g (𝟙 _) ()
  rw [comp_id] at p
  rw [p, isIso_comp_right_iff]
  exact T'.shiftedRestriction_isIso k g

private lemma isIso_atFocus {P : MarkedKernel.SegalKernel X.restrictPoint Y.restrictPoint}
    {Q : MarkedKernel.SegalKernel X Y} (t : RestrictionMap P Q) :
    IsIso (w.change.atRestrictKernel t ()) ↔ IsIso (t.atVertex ()) := by
  unfold Change.atRestrictKernel square
  rw [isIso_comp_right_iff]
  exact res_iff _ (T'.solution.hypotheses.split _) _

lemma iso_bare (k : EvaluationReflectsIso) (g : DerivedHom L'.moduleObj
      (DGModule.restrict w.targetMap L.moduleObj)) :
    IsIso ((w.homEquiv L' L g).atVertex ()) ↔ IsIso g := by
  rw [←isIso_atFocus w, ← isIso_atScreen w L' L g k,
      ← isIso_comp_left_iff (f := (T'.pairingMap L'.comparison).hom), law]
  have : IsIso (derivedRestrict (w.change.moduleMap.atVertex ()) (T.pairingMap L.comparison).hom) :=
    (derivedRestrict _).functor.map_isIso _
  rw [isIso_comp_right_iff]

lemma compatibleClasses_iff (k : EvaluationReflectsIso) :
    w.CompatibleClasses L' L ↔ L'.kernel.CompatibleRestriction L.kernel := by
  rw [CompatibleClasses, RepresentedKernel.moduleClass, RepresentedKernel.moduleClass,
      Comparison.pointedMap, markedClass_across]
  constructor
  · rintro ⟨g, h, p⟩
    exact ⟨_, (w.iso_bare L' L k g).2 h, (w.reflectsIso L' L g).mp p⟩
  · rintro ⟨t, h, p⟩
    obtain ⟨g, rfl⟩ := (w.homEquiv L' L).surjective t
    exact ⟨g, (w.iso_bare L' L k g).1 h, (w.reflectsIso L' L g).mpr p⟩

end Comparison
end EasternComparison

end

end OAI.Geometry.ExoticSphere

/-! Changing the pasted action. Assumes the abstract horizontal kernel composition. -/

namespace OAI.Geometry.ExoticSphere
open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open _root_.CategoryTheory hiding Arrow
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH
  OAI.CategoryTheory.BigradedDG.Morita.Pointed

variable {V : Type} {A : AlgebraDiagram V DGCat} {v : V}
  {e : V → ℤ} {X W Y : PointedAction A v}

structure ComposeKernel (X W Y : PointedAction A v) where
  op : MarkedKernel X W → MarkedKernel W Y → MarkedKernel X Y
  next {F F' G G'} : F.MapsTo F' → G.MapsTo G' →
    (op F G).MapsTo (op F' G')
  bimoduleClass (F G) : (op F G).bimoduleClass = G.bimoduleClass ≫ᶜ F.bimoduleClass

namespace ComposeKernel
variable {s : ComposeKernel X W Y}

structure RestrictionCompatible (s : ComposeKernel X W Y) where
  restrictPoint : ComposeKernel X.restrictPoint W.restrictPoint Y.restrictPoint
  restrictionMap {F F' G G'} : F'.CompatibleRestriction F → G'.CompatibleRestriction G →
    (restrictPoint.op F' G').CompatibleRestriction (s.op F G)

structure RestrictionProperties : Prop where
  reflectsIso : EvaluationReflectsIso
  preservesKernelClass {V : Type} {A : AlgebraDiagram V DGCat} {v : V} {X Y : PointedAction A v}
    {F : MarkedKernel X Y} {F' : MarkedKernel X.restrictPoint Y.restrictPoint} :
    F'.CompatibleRestriction F → F'.bimoduleClass = F.bimoduleClass

variable {H : MarkedPairing e X W} {G : MarkedPairing e W Y} {T : MarkedPairing e X Y}

def CompatibleComposition (s : ComposeKernel X W Y)
    (F : RepresentedKernel H) (L : RepresentedKernel G) (O : RepresentedKernel T) : Prop :=
  O.kernel = s.op F.kernel L.kernel

lemma exists_composite (s : ComposeKernel X W Y) (F : RepresentedKernel H) (L : RepresentedKernel G)
    (T : MarkedPairing e X Y) :
    ∃ O : RepresentedKernel T, s.CompatibleComposition F L O :=
  ⟨T.represent _, rfl⟩

variable {F : RepresentedKernel H} {L : RepresentedKernel G} {O : RepresentedKernel T}

lemma fitting_factorization (g : s.CompatibleComposition F L O) :
    O.kernel.bimoduleClass = L.kernel.bimoduleClass ≫ᶜ F.kernel.bimoduleClass := by
  unfold CompatibleComposition at g
  rw [g, s.bimoduleClass]

lemma fitting_le {R : RepresentedKernel H} {M : RepresentedKernel G} {P : RepresentedKernel T}
    (g : s.CompatibleComposition F L O) (h : s.CompatibleComposition R M P)
    (a : F.moduleClass ≪ᶜ R.moduleClass) (b : L.moduleClass ≪ᶜ M.moduleClass) :
    O.moduleClass ≪ᶜ P.moduleClass := by
  unfold CompatibleComposition at g h
  rw [RepresentedKernel.refinement_iff, g, h]
  exact s.next ((F.refinement_iff R).mp a) ((L.refinement_iff M).mp b)

variable {H' : H.RestrictedPairing} {G' : G.RestrictedPairing} {T' : T.RestrictedPairing}
variable (i : Comparison H H') (j : Comparison G G') (ℓ : Comparison T T')

lemma fitting_twin (b : RestrictionProperties) (d : RestrictionCompatible s)
    {F' : RepresentedKernel H'} {L' : RepresentedKernel G'} {O' : RepresentedKernel T'}
    (g : s.CompatibleComposition F L O) (h : d.restrictPoint.CompatibleComposition F' L' O')
    (x : i.CompatibleClasses F' F) (y : j.CompatibleClasses L' L) :
    ℓ.CompatibleClasses O' O := by
  unfold CompatibleComposition at g h
  rw [ℓ.compatibleClasses_iff O' O b.reflectsIso, g, h]
  exact d.restrictionMap ((i.compatibleClasses_iff _ _ b.reflectsIso).mp x)
    ((j.compatibleClasses_iff _ _ b.reflectsIso).mp y)

/-- Move a projector over an equivalence. -/
lemma representsComparison_step {M : PointedCategory}
    (m : KernelClass M W.pointedCategory) (r : KernelClass W.pointedCategory M)
    (rm : r ≫ᶜ m = KernelClass.unit _)
    (u : KernelClass W.pointedCategory H.targetPointed) (pu : H.RepresentsComparison u)
    (p : KernelClass Y.pointedCategory T.targetPointed) (pp : T.RepresentsComparison p)
    {F L O} (g : s.CompatibleComposition (F : RepresentedKernel H) (L : RepresentedKernel G)
        (O : RepresentedKernel T))
    (permit : ProjectorLift.LiftsProjectors (m ≫ᶜ u))
    (k : KernelClass M M) (hk : k.Projector) :
    ∃ h : KernelClass T.targetPointed atObjectUnit, O.moduleClass ≪ᶜ h ∧
      p ≫ᶜ h = L.kernel.bimoduleClass ≫ᶜ r ≫ᶜ k ≫ᶜ m ≫ᶜ F.kernel.bimoduleClass ≫ᶜ
        X.pointedCategory.basepointEvaluation := by
  obtain ⟨D, le, dp⟩ := permit k hk F.moduleClass
  obtain ⟨R, rfl⟩ := H.exists_representation D
  obtain ⟨P, t⟩ := s.exists_composite R L T
  refine ⟨P.moduleClass, fitting_le g t le (KernelClass.refines_refl _), ?_⟩
  rw [pp P, fitting_factorization t, KernelClass.assoc, ← pu R, ← pu F]
  congr 1
  rw [KernelClass.assoc, KernelClass.assoc] at dp
  rw [←dp, ←KernelClass.assoc, rm, KernelClass.unit_compose]

include i j in
lemma compositeKernel_eq (b : RestrictionProperties) (d : RestrictionCompatible s)
    {M : PointedCategory}
    (m : KernelClass M W.pointedCategory) (r : KernelClass W.pointedCategory M)
    (rm : r ≫ᶜ m = KernelClass.unit _)
    (u : KernelClass W.pointedCategory H'.targetPointed) (pu : H'.RepresentsComparison u)
    (p : KernelClass Y.pointedCategory T'.targetPointed) (pp : T'.RepresentsComparison p)
    (g : s.CompatibleComposition F L O)
    (permit : ProjectorLift.LiftsProjectors (m ≫ᶜ u))
    (k : KernelClass M M) (hk : k.Projector) :
    ∃ h : KernelClass T'.targetPointed atObjectUnit, ℓ.pointedMap.kernel ≫ᶜ O.moduleClass ≪ᶜ h ∧
      p ≫ᶜ h = L.kernel.bimoduleClass ≫ᶜ r ≫ᶜ k ≫ᶜ m ≫ᶜ F.kernel.bimoduleClass ≫ᶜ
        X.pointedCategory.basepointEvaluation := by
  obtain ⟨F', tw₁⟩ := H'.exists_representation (i.pointedMap.kernel ≫ᶜ F.moduleClass)
  obtain ⟨L', tw₂⟩ := G'.exists_representation (j.pointedMap.kernel ≫ᶜ L.moduleClass)
  obtain ⟨O', g'⟩ := d.restrictPoint.exists_composite F' L' T'
  have a := fitting_twin i j ℓ b d g g' tw₁ tw₂
  have f₁ := b.preservesKernelClass ((i.compatibleClasses_iff _ _ b.reflectsIso).mp tw₁)
  have f₂ := b.preservesKernelClass ((j.compatibleClasses_iff _ _ b.reflectsIso).mp tw₂)
  unfold Comparison.CompatibleClasses at a
  rw [← a, ← f₁, ← f₂]
  exact representsComparison_step (s := d.restrictPoint) (H := H') (T := T') (G := G')
    m r rm u pu p pp g' permit k hk

end ComposeKernel
end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere
open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG.Morita.Pointed _root_.CategoryTheory
  Excision.ChamberSquare
open Category OAI.CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor

variable {V : Type} {A : AlgebraDiagram V DGCat} {v : V} {e : V → ℤ}
  {X Y : PointedAction A v} {p q : PointedSquare} (T : MarkedPairing e X Y)

abbrev MarkedPairing.pointedTarget (T : MarkedPairing e X Y) := pointedCategory T.target T.targetObj

abbrev PointedAction.markedCategory (Y : PointedAction A v) :=
  Excision.ChamberSquare.pointedCategory Y.category Y.basepoint

structure RestrictedAction where
  restrictedPairing : T.RestrictedPairing
  comparison : Comparison T restrictedPairing
  actionKernel : KernelClass Y.pointedCategory restrictedPairing.targetPointed
  realizesKernel : restrictedPairing.RepresentsComparison actionKernel
  preservesProjectorLifts {D : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory} (m : PointedFunctor D Y.pointedCategory) :
    m.IsMoritaEquivalence → ProjectorLift.LiftsProjectors (m.kernel ≫ᶜ actionKernel)

structure ComparisonSquare
    (g : SquareMap p q) (a : q.T ⟶ Y.markedCategory) (b : q.Z ⟶ T.pointedTarget)
    extends RestrictedAction T where
  factoringKernel : KernelClass (underlyingPointed p.Z) restrictedPairing.targetPointed
  east_commutes : (underlyingPointedMap (g.T ≫ a)).kernel ≫ᶜ actionKernel = (underlyingPointedMap p.east).kernel ≫ᶜ factoringKernel
  target_commutes : factoringKernel ≫ᶜ comparison.pointedMap.kernel = (underlyingPointedMap (g.Z ≫ b)).kernel

abbrev firstInclusion (Y X : PointedAction A v) : Y.category ⟶ Y.tensor X :=
  Grassmann.alongA Y.category (B := DGCat.opp.obj X.category) X.basepoint

structure MarkedInclusion (R : Excision.ChamberSquare.PointedCategory) (a : R ⟶ Y.markedCategory)
    (i : R.right ⟶ T.moduleDiagram.atVertex v) : Prop where
  obj_marker : i.obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker R) = T.sourceObj
  inclusion_commutes : i ≫ T.pairingData.split.atVertex v = a.right ≫ firstInclusion Y X

structure InducedAction
    (g : SquareMap p q) (a : q.T ⟶ Y.markedCategory) (r : q.Z ⟶ T.pointedTarget) where
  i : q.T.right ⟶ T.moduleDiagram.atVertex v
  markedInclusion : MarkedInclusion T q.T a i
  algebraDiagram : AlgebraDiagram Unit DGCat
  algebraRep : AlgebraRep algebraDiagram
  moduleDiagram : ModuleDiagram algebraDiagram
  coaction : ModuleCocone algebraRep moduleDiagram p.Z.right
  b : AlgebraDiagram.Map (constantAt v) algebraDiagram T.algebraDiagram
  f : ModuleDiagram.Map b moduleDiagram T.moduleDiagram
  c : AlgebraRep.Map b algebraRep T.algebraRep
  z : p.Z.right ⟶ T.target
  z_sq : z = (g.Z ≫ r).right
  restrictionLift : RestrictPoint.RestrictionLift T.pairingData coaction c f z
  k : p.T.right ⟶ moduleDiagram.atVertex ()
  k_sq : k ≫ f.atVertex () = g.T.right ≫ i
  east_fac : k ≫ coaction.leg () = p.east.right
  morita : DGCat.MoritaEquivalence (g.T ≫ a).right
  bcFactorization : ProjectorLift.BeckChevalleyFactorization p.east.right

lemma morita_pointed {P Q : Excision.ChamberSquare.PointedCategory} (f : P ⟶ Q)
    (h : DGCat.MoritaEquivalence f.right) :
    (underlyingPointedMap f).IsMoritaEquivalence := by

  constructor
  · rw [underlyingPointedMap, strict, fullyFaithful_of]
    exact (DGCat.qff_iff_quasiFunctor _).mp h.1
  · rw [underlyingPointedMap, generates_of_represents _ _ (represents_strict _ _)]
    exact h.2

namespace MarkedInclusion

variable {T}
  {R : Excision.ChamberSquare.PointedCategory} {a : R ⟶ Y.markedCategory} {i : R.right ⟶
      T.moduleDiagram.atVertex v}
    (d : MarkedInclusion T R a i) {w : R ⟶ T.pointedTarget}

abbrev pointedMap := EasternComparison.pointedMap i d.obj_marker

include d in
private lemma to_splitMap :
    d.pointedMap ≫ᵥ T.splitMap = underlyingPointedMap a ≫ᵥ Y.pointedFirstInclusion X := by
  unfold MarkedInclusion.pointedMap MarkedPairing.splitMap PointedAction.pointedFirstInclusion
    pointedFirstInclusion underlyingPointedMap EasternComparison.pointedMap
  erw [← strict_comp, ← strict_comp]
  exact strict_congr d.inclusion_commutes

include d in
private lemma to_coactionMap (hw : i ≫ T.pairingData.cocone.leg v = w.right) :
    d.pointedMap ≫ᵥ T.coactionMap = underlyingPointedMap w := by
  unfold MarkedInclusion.pointedMap MarkedPairing.coactionMap EasternComparison.pointedMap
  rw [← strict_comp]
  exact strict_congr hw

include d in
lemma representsComparison
    (mor : (underlyingPointedMap a).IsMoritaEquivalence)
    (hw : i ≫ T.pairingData.cocone.leg v = w.right) :
    T.RepresentsComparison ((underlyingPointedMap a).rightAdjoint ≫ᶜ
        (underlyingPointedMap w).kernel) := by
  rw [←d.to_coactionMap hw, kernel_compose, ←KernelClass.assoc]
  apply MarkedPairing.representsComparison_coactionMap
  erw [KernelClass.assoc, ← kernel_compose, d.to_splitMap, kernel_compose, ←KernelClass.assoc,
      mor.rightAdjoint_kernel, KernelClass.unit_compose]

end MarkedInclusion

lemma allows_gap [ProjectorLift.ProjectorLiftCriterion]
    {R S : Excision.ChamberSquare.PointedCategory}
    (f : R ⟶ S) (g : ProjectorLift.BeckChevalleyFactorization f.right)
    {J : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory}
      (w : PointedFunctor (underlyingPointed R) J) (hw : w.IsMoritaEquivalence)
    {D : CategoryTheory.BigradedDG.Morita.Pointed.PointedCategory} (m : PointedFunctor D J)
      (hm : m.IsMoritaEquivalence) :
    ProjectorLift.LiftsProjectors (m.kernel ≫ᶜ w.rightAdjoint ≫ᶜ
        (underlyingPointedMap f).kernel) := by
  rw [←KernelClass.assoc]
  refine ProjectorLift.ProjectorLiftCriterion.liftsProjectors _ (w.kernel ≫ᶜ m.rightAdjoint) ?_ ?_ _
    _ g
  · rw [KernelClass.assoc, ←KernelClass.assoc w.rightAdjoint, hw.rightAdjoint_kernel,
        KernelClass.unit_compose, hm.kernel_rightAdjoint]
  · rw [KernelClass.assoc, ←KernelClass.assoc m.rightAdjoint, hm.rightAdjoint_kernel,
        KernelClass.unit_compose, hw.kernel_rightAdjoint]

namespace InducedAction

variable {T} {g : SquareMap p q}
  {a : q.T ⟶ Y.markedCategory} {r : q.Z ⟶ T.pointedTarget}
  (k : InducedAction T g a r)

lemma inclusion_commutes :
    k.k ≫ k.restrictionLift.restrictPoint.split.atVertex () = (g.T ≫ a).right ≫
      firstInclusion Y X := by
  rw [RestrictPoint.RestrictionLift.split_bare, ←Category.assoc, k.k_sq,
    Category.assoc, k.markedInclusion.inclusion_commutes, ←Category.assoc]
  rfl

abbrev basepoint := k.k.obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker p.T)

lemma pairObj : (k.f.atVertex ()).obj k.basepoint = T.sourceObj :=
  (DGCat.obj_congr k.k_sq _).trans
    ((congrArg k.i.obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker g.T)).trans
        k.markedInclusion.obj_marker)

variable [HasTransposition]

def restrictedPairing : T.RestrictedPairing where
  target := p.Z.right
  targetObj := CategoryTheory.BigradedDG.Morita.DGAlgebra.marker p.Z
  zero := T.zero
  algebraDiagram := k.algebraDiagram
  algebraRep := k.algebraRep
  moduleDiagram := k.moduleDiagram
  pairingData := k.restrictionLift.restrictPoint
  solution := k.restrictionLift.restrictPoint_valid.equivalenceData
  sourceObj := k.basepoint
  splits := by
    rw [RestrictPoint.RestrictionLift.split_bare]
    exact (congrArg (T.pairingData.split.atVertex v).obj k.pairObj).trans T.splits
  joins := (DGCat.obj_congr k.east_fac _).trans (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker p.east)

def comparison : Comparison T k.restrictedPairing where
  targetMap := k.z
  targetObj_eq := (DGCat.obj_congr k.z_sq _).trans (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker _)
  pairObj := k.pairObj
  change := k.restrictionLift.change
  translation := k.restrictionLift.change.changeEquiv ..

lemma restrictedInclusion : MarkedInclusion k.restrictedPairing p.T (g.T ≫ a) k.k :=
  ⟨rfl, k.inclusion_commutes⟩

def comparisonSquare [ProjectorLift.ProjectorLiftCriterion] : ComparisonSquare T g a r where
  restrictedPairing := k.restrictedPairing
  comparison := k.comparison
  factoringKernel := KernelClass.unit (underlyingPointed p.Z)
  actionKernel := (underlyingPointedMap (g.T ≫ a)).rightAdjoint ≫ᶜ (underlyingPointedMap p.east).kernel
  realizesKernel :=
    k.restrictedInclusion.representsComparison (w := Excision.ChamberSquare.pointedMap _ _ p.east.right (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker p.east))
      (morita_pointed _ k.morita) k.east_fac
  preservesProjectorLifts := allows_gap p.east k.bcFactorization _ (morita_pointed _ k.morita)
  east_commutes := by
    erw [←KernelClass.assoc, (morita_pointed _ k.morita).kernel_rightAdjoint,
        KernelClass.unit_compose, KernelClass.compose_unit]
  target_commutes := by
    erw [KernelClass.unit_compose]
    exact congrArg kernel (strict_congr k.z_sq)

end InducedAction
end EasternComparison

end

end OAI.Geometry.ExoticSphere

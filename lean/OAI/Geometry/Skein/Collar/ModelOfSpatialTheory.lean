import OAI.CategoryTheory.DG.DGCat.HomVectors
import OAI.CategoryTheory.DG.DGCat.OppositeEquivalences
import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.DG.SiftedTensor
import OAI.CategoryTheory.DG.SubstitutionDescent
import OAI.Geometry.Skein.Collar.EquivariantModel
import OAI.Geometry.Skein.Collar.Interpolation
import OAI.Geometry.Skein.Collar.PhaseDiagrams

/-!
A spatial theory compatible with reflection induces an equivariant model of the collar grammar.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing EnhancedSewing.PhaseMode _root_.CategoryTheory Functor Category

universe v u v' u' v'' u''

section Filter

open OAI.CategoryTheory.DG

variable {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]
  {t : MonoidalInvolution C}

structure StrictPhaseSystem where
  atPhase : PhaseMode → ReflectionIndex.{v, u}
  forgetPhase (h) : ReflectionFunctor (atPhase h) (atPhase bare)
  clear : (forgetPhase bare).functor = 𝟭 _

namespace StrictPhaseSystem
variable (A : StrictPhaseSystem.{v, u}) (B : StrictPhaseSystem.{v', u'})

abbrev toPhaseSystem : PhaseSystem := ⟨A.atPhase, A.forgetPhase lifted⟩

lemma clear_pull (t : MonoidalInvolution C) : (A.forgetPhase bare).pull t = 𝟭 _ := by
  rw [show _ = ReflectionFunctor.id _ from ReflectionFunctor.ext A.clear, ReflectionFunctor.pull_id]

def forgetMarkPhase (x : A.toPhaseSystem.PhaseDiagrams t) : ∀ h,
    x.node h ⟶ ((A.forgetPhase h).pull t).obj (x.node bare)
  | lifted => x.send
  | bare => (eqToHom (A.clear_pull t).symm).app (x.node bare)

lemma forgetMarkPhase_nat {x y : A.toPhaseSystem.PhaseDiagrams t} (f : x ⟶ y) (h i) :
    (f.map h).hom.app i ≫ (A.forgetMarkPhase y h).hom.app i =
      (A.forgetMarkPhase x h).hom.app i ≫ (f.map bare).hom.app
        ((A.forgetPhase h).functor.obj i) := by
  cases h
  · exact congrArg (fun g => g.hom.app i)
      ((eqToHom (A.clear_pull t).symm).naturality (f.map bare))
  · exact congrArg (fun g => g.hom.app i) f.w

lemma forgetMarkPhase_bare (x : A.toPhaseSystem.PhaseDiagrams t) (i) :
    (A.forgetMarkPhase x bare).hom.app i =
    eqToHom (congrArg
      (fun g => (x.node bare).obj.obj (g.obj i)) A.clear.symm) := by
  rw [StrictPhaseSystem.forgetMarkPhase, eqToHom_app]
  suffices ∀ (y z : A.toPhaseSystem.reflectedDiagrams t bare) (e : y = z), (eqToHom e).hom.app i =
      eqToHom (congrArg (fun y => y.obj.obj i) e) from this _ _ _
  rintro _ _ rfl; rfl

lemma clear_forgetMarkPhase (x : A.toPhaseSystem.PhaseDiagrams t) (i) :
    HEq ((A.forgetMarkPhase x bare).hom.app i) (𝟙 ((x.node bare).obj.obj i)) := by
  rw [A.forgetMarkPhase_bare]
  suffices ∀ (y z : C) (e : y = z), HEq (eqToHom e) (𝟙 y) from this _ _ _
  rintro _ _ rfl; rfl

lemma forgetMarkPhase_map (k : PhaseMorphism A.toPhaseSystem B.toPhaseSystem) (h)
    (y : B.toPhaseSystem.PhaseDiagrams t) (i)
    (e : (k.axis h).comp (B.forgetPhase h) = (A.forgetPhase h).comp (k.axis bare)) :
    (A.forgetMarkPhase ((k.move t).obj y) h).hom.app i =
      (B.forgetMarkPhase y h).hom.app ((k.axis h).functor.obj i) ≫ eqToHom (congrArg
        (fun c : ReflectionFunctor (A.atPhase h) (B.atPhase bare) => (y.node bare).obj.obj (c.functor.obj i)) e) := by
  cases h
  · rw [forgetMarkPhase_bare, forgetMarkPhase_bare, eqToHom_trans]
  · exact k.send_app t y i

end StrictPhaseSystem

end Filter

section Studio

namespace DiagramSystem
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat PhaseSystem
attribute [local instance] DGCat.relativeDK

abbrev erased : StrictPhaseSystem where
  atPhase h := { J := TermContext (BoundaryColor h), reflection := reflection h }
  forgetPhase h := ⟨_, (forget h).strictOnSlots.preservesSlots, (forget_minus h).symm⟩
  clear := forget_bare

abbrev geometricColor : StrictPhaseSystem where
  atPhase h := { J := TotalContext (FamilyColor h), reflection := reflectionFamilyColor h }
  forgetPhase h := ⟨_, (forgetFamilyColor h).strictOnSlots.preservesSlots, (forget_minusFamilyColor h).symm⟩
  clear := forgetFamilyColor_bare

abbrev spatialSystem : StrictPhaseSystem where
  atPhase h := { J := SpatialAlgebra.Index (SpatialAlgebra.allSignatures h), reflection := SpatialAlgebra.reversal h }
  forgetPhase h := ⟨_, SpatialAlgebra.tight_dim h, (SpatialAlgebra.dim_minus h).symm⟩
  clear := SpatialAlgebra.dim_bare

abbrev smallSystem : PhaseSystem where
  atPhase h :=
             { J := TermContext (SmallColor h),
               reflection := ⟨_, (minusSmallColor h).strictOnSlots.preservesSlots.toPreservesCuts, minusSmallColor_sq h⟩ }
  forgetPhase := ⟨_, (forgetSmallColor lifted).strictOnSlots.preservesSlots, (forget_minusSmallColor lifted).symm⟩

abbrev cell : PhaseSystem where
  atPhase h :=
             { J := TotalContext (SmallFamilyColor h),
               reflection := ⟨_, (minusSmallFamilyColor h).strictOnSlots.preservesSlots.toPreservesCuts, minusSmallFamilyColor_sq h⟩ }
  forgetPhase := ⟨_, (forgetSmallFamilyColor lifted).strictOnSlots.preservesSlots, (forget_minusSmallFamilyColor lifted).symm⟩

def drop : PhaseMorphism geometricColor.toPhaseSystem erased.toPhaseSystem where
  axis h := ⟨_, tight_forgetGeometry h, rfl⟩
  cross := rfl

lemma cover_drop : drop.EssSurj := by
  intro h
  constructor
  intro y
  let p := Opposite.op Topology.Prism.interval
  exact ⟨⟨p, y.post FamilyColor.mk⟩, ⟨Iso.refl _⟩⟩

def projection : PhaseMorphism geometricColor.toPhaseSystem spatialSystem.toPhaseSystem where
  axis h := ⟨_, tight_project h, (project_minus h).symm⟩
  cross := ReflectionFunctor.ext (project_forget lifted).symm

def inclusion : PhaseMorphism smallSystem erased.toPhaseSystem where
  axis h := ⟨_, (inSmallColor h).strictOnSlots.preservesSlots, rfl⟩
  cross := rfl

lemma inclusion_isEquivalence : inclusion.IsEquivalence := smallColor_isEquivalence

def smallFamilyInclusion : PhaseMorphism cell geometricColor.toPhaseSystem where
  axis h := ⟨_, (inSmallFamilyColor h).strictOnSlots.preservesSlots, rfl⟩
  cross := rfl

lemma smallFamilyInclusion_isEquivalence : smallFamilyInclusion.IsEquivalence := smallFamilyColor_isEquivalence

def lower : PhaseMorphism cell smallSystem where
  axis h := ⟨_, PullbackColor.tight_liftInterpretation (inSmallColor h), rfl⟩
  cross := rfl

lemma square : smallFamilyInclusion.comp drop = lower.comp inclusion :=
  PhaseMorphism.ext (funext fun h => ReflectionFunctor.ext (PullbackColor.square (inSmallColor h)))

variable {S : SpatialAlgebra.PhasePair} (R : S.Reflection)

private def ofReflectedPhases (A : PhaseSystem.{v, u})
    {x : ∀ h, SplitDiagram (A.atPhase h).J DGCat}
    (p : ∀ h, (opInvolution.diagramInvolution (A.atPhase h).reflection).Equivariant (x h))
    (f : x lifted ⟶ A.forgetPhase.tight.pullObj (x bare))
    (e : (p lifted).Intertwines ((A.forgetPhase.between opInvolution).fixed (p bare)) f) :
    A.PhaseDiagrams opInvolution where
  node h := ⟨_, p h⟩
  send := ⟨f, e⟩

def spatialDiagram : spatialSystem.toPhaseSystem.PhaseDiagrams opInvolution :=
  ofReflectedPhases _ (fun h => (R.mirror h).image) S.forgetPhase.globalDiagramDim
    R.symmetry.labelledDiagram

lemma forgetMarkPhase_title (h i) :
    (spatialSystem.forgetMarkPhase (spatialDiagram R) h).hom.app i =
      (S.erasing h).diagramArrow i := by
  cases h
  · obtain ⟨j, rfl⟩ : ∃ j, (SpatialAlgebra.dim bare).obj j = i := ⟨_, SpatialAlgebra.dim_bare_obj i⟩
    rw [StrictPhaseSystem.forgetMarkPhase_bare]
    exact (SpatialAlgebra.forgetPhaseBare_labelledDiagramArrow _ j).symm
  · rfl

def spatial : geometricColor.toPhaseSystem.PhaseDiagrams opInvolution :=
  (projection.move opInvolution).obj (spatialDiagram R)

lemma forgetMarkPhase_spatial (h i) :
    (geometricColor.forgetMarkPhase (spatial R) h).hom.app i =
      (S.erasing h).diagramArrow ((project h).obj i) :=
  (geometricColor.forgetMarkPhase_map spatialSystem projection h (spatialDiagram R) i
    (ReflectionFunctor.ext (project_forget h).symm)).trans (forgetMarkPhase_title R h _)

lemma forgetMarkPhase_drop (x : erased.toPhaseSystem.PhaseDiagrams opInvolution) (h i) :
    (geometricColor.forgetMarkPhase ((drop.move opInvolution).obj x) h).hom.app i =
      (erased.forgetMarkPhase x h).hom.app ((forgetGeometry h).obj i) :=
  geometricColor.forgetMarkPhase_map erased drop h x i rfl

end DiagramSystem
end Studio

section Manifest

namespace DiagramSystem
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat PhaseSystem
attribute [local instance] DGCat.relativeDK

variable {S : SpatialAlgebra.PhasePair} (R : S.Reflection)

private lemma stablyCofibrant {J : Type u} [Category.{v} J] [HasProjections J]
    {X : SplitDiagram J DGCat}
    (h : X.LargeUnderlyingCofibrant) : StablyCofibrant X :=
  fun t => (SplitDiagram.largeUnderlyingCofibrant_small _).mp
    ((t.largeUnderlyingCofibrant_pull_iff X).mpr h)

private lemma ray {X : ReflectionIndex.{v, u}} {Y : ReflectionIndex.{v', u'}}
    (k : ReflectionFunctor X Y) (x : X.ReflectedDiagrams opInvolution)
      (y : Y.ReflectedDiagrams opInvolution)
    (f : x ⟶ (k.pull opInvolution).obj y) (i) :
    f.hom.app i ≫ y.fixed.component (k.functor.obj i) ≫ eqToHom
      (congrArg (fun g : X.J ⥤ Y.J => opp.obj (y.obj.obj (g.obj i))) k.tilt) =
      x.fixed.component i ≫ opp.map (f.hom.app (X.reflection.swap.obj i)) :=
  (InvolutionData.Equivariant.equivariant_pull_iff k.tight.toPreservesCuts k.tilt x.fixed y.fixed
      _).mp f.equivariant i

def toEquivariantModel
    (B : geometricColor.toPhaseSystem.PhaseDiagrams opInvolution)
    (E : erased.toPhaseSystem.PhaseDiagrams opInvolution)
    (D : erased.toPhaseSystem.PhaseDiagrams opInvolution)
    (toTitle : B ⟶ spatial R)
    (toErase : B ⟶ (drop.move opInvolution).obj E)
    (finish : E ⟶ D)
    (cleanB : levelwiseCofibrant B)
    (cleanE : levelwiseCofibrant E)
    (cleanD : levelwiseCofibrant D)
    (shapeB : levelwiseSegal B)
    (shapeE : levelwiseSegal E)
    (shapeD : levelwiseSegal D)
    (sharpE : levelwiseAcyclicMatching E)
    (sharpD : levelwiseAcyclicMatching D)
    (done : ∀ h i, arity i = 1 → ((D.node h).obj.obj i).bundled.IsComplete)
    (we_toTitle : levelwiseWE toTitle)
    (we_toErase : levelwiseWE toErase)
    (morita_finish : ∀ h i, MoritaEquivalence ((finish.map h).hom.app i)) : EquivariantModel R where
  toSpatial h := (toTitle.map h).hom
  toClasses h := (toErase.map h).hom
  completion h := (finish.map h).hom
  we_toSpatial := we_toTitle
  we_toClasses := we_toErase
  morita_completion := morita_finish
  complete_singleton := done
  familyDiagram h := (B.node h).obj
  familyCofibrant h := stablyCofibrant (cleanB h)
  segalFamily := shapeB
  reflectFamily h := (B.node h).fixed
  forgetFamilyPhase h := (geometricColor.forgetMarkPhase B h).hom
  forgetFamilyPhase_bare := geometricColor.clear_forgetMarkPhase B
  forgetFamilyPhase_mirror h := ray (geometricColor.forgetPhase h) (B.node h) (B.node bare) (geometricColor.forgetMarkPhase B h)
  classDiagram h := (E.node h).obj
  classesCofibrant h := stablyCofibrant (cleanE h)
  segalClasses := shapeE
  reflectClasses h := (E.node h).fixed
  forgetClassPhase h := (erased.forgetMarkPhase E h).hom
  forgetClassPhase_bare := erased.clear_forgetMarkPhase E
  forgetClassPhase_mirror h := ray (erased.forgetPhase h) (E.node h) (E.node bare) (erased.forgetMarkPhase E h)
  classesAcyclicMatching := sharpE
  completedDiagram h := (D.node h).obj
  completedCofibrant h := stablyCofibrant (cleanD h)
  segalCompleted := shapeD
  reflectCompleted h := (D.node h).fixed
  forgetCompletedPhase h := (erased.forgetMarkPhase D h).hom
  forgetCompletedPhase_bare := erased.clear_forgetMarkPhase D
  forgetCompletedPhase_mirror h := ray (erased.forgetPhase h) (D.node h) (D.node bare) (erased.forgetMarkPhase D h)
  completedAcyclicMatching := sharpD
  completion_mirror h := (InvolutionData.Equivariant.equivariant_component_iff _ _ _).mp (finish.map h).equivariant
  toSpatial_mirror h := ray (projection.axis h) (B.node h) ((spatialDiagram R).node h) (toTitle.map h)
  toClasses_mirror h := ray (drop.axis h) (B.node h) (E.node h) (toErase.map h)
  completion_erase := erased.forgetMarkPhase_nat finish
  toSpatial_erase h i := by rw [← forgetMarkPhase_spatial R h i]; exact geometricColor.forgetMarkPhase_nat toTitle h i
  toClasses_erase h i := by rw [← forgetMarkPhase_drop E h i]; exact geometricColor.forgetMarkPhase_nat toErase h i

end DiagramSystem
end Manifest

section Backstage

open OAI.CategoryTheory.DG

lemma project_step (h : PhaseMode) {P Q : Topology.Prismᵒᵖ} (s : P ⟶ Q)
    (b : TermContext (FamilyColor h P)) :
    (project h).map (Grothendieck.lift _ s b) =
      SpatialAlgebra.Index.step ((project h).obj ⟨_, b⟩) s.unop :=
  SpatialAlgebra.Index.ext rfl fun i => ExpressionFamily.operation_var Q.unop
    (fun i => (b.color i).boundaryColor) i

namespace DiagramSystem
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat PhaseSystem
attribute [local instance] DGCat.relativeDK

variable {S : SpatialAlgebra.PhasePair} (R : S.Reflection)

lemma shape_spatial : levelwiseSegal (spatial R) :=
  fun h => (S.isLocal h).labelledDiagram.segal.pull (tight_project h).toPreservesCuts

abbrev splitPrismAction (h) :=
  Grothendieck.splitPrismAction (IndexedSubstitution.indexedCat (SmallFamilyColor h))

attribute [local instance low] ConstantIndex.indexedSubstitution

lemma erasure (h) :
    LocalDescent (splitPrismAction h) (SplitPrismAction.constant _) (lower.axis h).functor :=
  (PullbackColor.scrub (inSmallColor h)).localDescent.comp (ConstantIndex.localDescent
      (TermContext.uniqueNullary _))

def centered (x : cell.PhaseDiagrams opInvolution) :=
  ∀ h, (splitPrismAction h).activeCat.IsLocal (x.node h).obj.activeCat

lemma centered_spatial : centered ((smallFamilyInclusion.move opInvolution).obj (spatial R)) := by
  intro h
  refine Grothendieck.ActiveLocal.isLocal (fun {P Q} s b => ?_)
  let z : TermContext (FamilyColor h P) := ((inSmallFamilyColor h).map P).raw.obj b
  let step := Grothendieck.lift (IndexedSubstitution.indexedCat (SmallFamilyColor h)) s b
  have e : (project h).map ((inSmallFamilyColor h).totalMap.map step) =
      SpatialAlgebra.Index.step ((project h).obj ⟨_, z⟩) s.unop := project_step h s z
  have a :=
    (tight_project h).active ((inSmallFamilyColor h).strictOnSlots.preservesSlots.active (f := step)
    (Grothendieck.activeCatLift (IndexedSubstitution.indexedCat (SmallFamilyColor h)) s b).active)
  change WeakEq ((SpatialAlgebra.labelledDiagram (S.globalDiagram h)).map a)
  simp only [e]
  exact (S.isLocal h).labelledDiagram.prismLocal _ _

lemma centered_iff_of_levelwiseWE {x y : cell.PhaseDiagrams opInvolution} {f : x ⟶ y}
    (w : levelwiseWE f) :
    centered x ↔ centered y :=
  forall_congr' fun h => (splitPrismAction h).activeCat.isLocal_weakEq_iff
    (f := (SplitDiagram.forget _ _).map (f.map h).hom) (fun i => w h i.underlying)

lemma levelwiseWE_unit {x : cell.PhaseDiagrams opInvolution} (h : levelwiseCofibrant x)
    (q : centered x) :
    levelwiseWE (lower.assignInputs opInvolution x) :=
  fun p => (erasure p).unit_weakEq ((SplitDiagram.largeUnderlyingCofibrant_small _).mp (h p)) (q p)

lemma exists_equivariantDescent (B : geometricColor.toPhaseSystem.PhaseDiagrams opInvolution)
    (h : levelwiseCofibrant B)
    (f : B ⟶ spatial R) (w : levelwiseWE f) :
    ∃ (x : erased.toPhaseSystem.PhaseDiagrams opInvolution) (g : B ⟶
        (drop.move opInvolution).obj x),
      levelwiseCofibrant x ∧ levelwiseSegal x ∧ levelwiseWE g := by
  have hx := (smallFamilyInclusion_isEquivalence.clean _).mpr h
  have q :=
    (centered_iff_of_levelwiseWE (smallFamilyInclusion.preserves_levelwiseWE w)).mpr
      (centered_spatial R)
  obtain ⟨x, g, c, v⟩ :=
    drop.exportPage smallFamilyInclusion_isEquivalence inclusion_isEquivalence lower square B h (levelwiseWE_unit hx q)
  exact ⟨x, g, c, (cover_drop.shape x).mp
    (v.shape.mp (w.shape.mpr (shape_spatial R))), v⟩

end DiagramSystem
end Backstage

section Completion

namespace DiagramSystem
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat PhaseSystem

lemma sustain : opInvolution.toInvolutionData.Preserves (trivialFib DGCat) :=
  fun {_ _} f => (trivialFib_opp f).mpr

attribute [local instance] sifted_tensor

section Morita

lemma exists_moritaCompletion (x : erased.toPhaseSystem.PhaseDiagrams opInvolution)
    (c : levelwiseCofibrant x) (h : levelwiseAcyclicMatching x) :
    ∃ (y : erased.toPhaseSystem.PhaseDiagrams opInvolution) (f : x ⟶ y), levelwiseCofibrant y ∧
      levelwiseAcyclicMatching y ∧
      (∀ p i, MoritaEquivalence ((f.map p).hom.app i)) ∧
      ∀ p i, arity i = 1 → ((y.node p).obj.obj i).bundled.IsComplete :=
  inclusion_isEquivalence.finish sustain etaPerf homotopicalOppMorita weakEq_etaPerf
    (fun a => a.bundled.IsComplete)
    moritaComplete_perf (fun _ _ _ w => DKEquivalence.moritaComplete (dk_trivialFib w))
      (fun _ _ _ w => MoritaEquivalence.moritaComplete w)
    x c (fun p => (h p).segal)

end Morita

attribute [local instance] relativeDK

lemma cut (x : erased.toPhaseSystem.PhaseDiagrams opInvolution) (c : levelwiseCofibrant x)
    (h : levelwiseSegal x) :
    ∃ (y : erased.toPhaseSystem.PhaseDiagrams opInvolution) (f : x ⟶ y), levelwiseCofibrant y ∧
      levelwiseAcyclicMatching y ∧ levelwiseWE f := by
  obtain ⟨y, f, d, s, w, _⟩ := inclusion_isEquivalence.finish sustain (𝟙 _) homotopicalOppDK (WeakEq.id _)
    (fun _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) x c h
  exact ⟨y, f, d, s, w⟩

end DiagramSystem
end Completion

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat PhaseSystem DiagramSystem
attribute [local instance] DGCat.relativeDK

theorem exists_equivariantModel {S : SpatialAlgebra.PhasePair} (R : S.Reflection) :
    Nonempty (EquivariantModel R) := by
  obtain ⟨B, t, cB, wt⟩ := smallFamilyInclusion_isEquivalence.resolve sustain (spatial R)
  obtain ⟨x, f, cx, sx, wf⟩ := exists_equivariantDescent R B cB t wt
  obtain ⟨E, g, cE, hE, wg⟩ := cut x cx sx
  obtain ⟨D, d, cD, hD, md, p⟩ := exists_moritaCompletion E cE hE
  exact ⟨toEquivariantModel R B E D t (f ≫ (drop.move opInvolution).map g) d
    cB cE cD (wt.shape.mpr (shape_spatial R)) (wg.shape.mp sx) (fun _ => (hD _).segal)
    hE hD p wt (wf.comp (drop.preserves_levelwiseWE wg)) md⟩

end

end OAI.Geometry.Skein.Collar

import OAI.CategoryTheory.GroupoidCoefficients.InvariantFunctions
import OAI.Geometry.ExoticSphere.Holonomy.AtlasComparison

/-!
Surface reversal acts on the discrete and path models and on the maps comparing them.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category OAI.CategoryTheory.GroupoidCoefficients
  OAI.RepresentationTheory.Graded Skein.EnhancedSewing
attribute [local instance] DGCat.relativeDK

universe u v u' v'
variable {A : Atlas}

variable (n : Reflections A) (s : A.Decomposable)

section Blades
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

def signedReflection (X : SplitDiagram (ReflectionContexts n) C) :
    (includeDirect_preservesCuts n).pullObj X ⟶
      (reflectionFunctor_preservesCuts n).pullObj ((includeDirect_preservesCuts n).pullObj X) :=
  ((includeDirect_preservesCuts n).pullNat C ((reflectionFunctor_preservesCuts n).comp (includeDirect_preservesCuts n))
    (turn n) (active_turn n)).app X

/-- Extension to `ReflectionContexts`. -/
abbrev reflectedDiagram (X : SplitDiagram SurfaceContexts C) :
    SplitDiagram (ReflectionContexts n) C :=
  ((allowFlip_preservesCuts n).comp (up_preservesCuts s true)).pullObj X

def includeDirectLine (X : SplitDiagram SurfaceContexts C) :
    (includeDirect_preservesCuts n).pullObj (reflectedDiagram n s X) ⟶ restrictToAtlas s X :=
  𝟙 (restrictToAtlas s X)

def includeDirectLap (X : SplitDiagram SurfaceContexts C) :
    restrictToAtlas s X ⟶ (includeDirect_preservesCuts n).pullObj (reflectedDiagram n s X) :=
  𝟙 (restrictToAtlas s X)

lemma includeDirectLine_lap (X : SplitDiagram SurfaceContexts C) :
    includeDirectLine n s X ≫ includeDirectLap n s X = 𝟙 _ :=
  id_comp (𝟙 (restrictToAtlas s X))

lemma includeDirectLap_line (X : SplitDiagram SurfaceContexts C) :
    includeDirectLap n s X ≫ includeDirectLine n s X = 𝟙 _ :=
  id_comp (𝟙 (restrictToAtlas s X))

lemma includeDirectLine_iso (X : SplitDiagram SurfaceContexts C) :
    IsIso (includeDirectLine n s X) :=
  ⟨includeDirectLap n s X, includeDirectLine_lap .., includeDirectLap_line ..⟩

def reflectionMap (X : SplitDiagram SurfaceContexts C) :
    restrictToAtlas s X ⟶ (reflectionFunctor_preservesCuts n).pullObj (restrictToAtlas s X) :=
  signedReflection n (reflectedDiagram n s X)

def reflectContext (x : AtlasContexts A) :
    (includeContexts s false).obj x ⟶ (includeContexts s false).obj x :=
  (includeContexts s true).map ((allowFlip n).map ((turn n).app x))

lemma reflectionMapActive (x : AtlasContexts A) : Active (reflectContext n s x) :=
  (up_preservesCuts s true).active ((allowFlip_preservesCuts n).active (active_turn n x))

lemma reflectContext_reflectionArrow (x : AtlasContexts A) :
    reflectContext n s x = (includeContexts s true).map (reflectionArrow n x) :=
  congrArg _ (allowFlip_turn n x)

lemma reflectionMap_app (X : SplitDiagram SurfaceContexts C) (x) :
    (reflectionMap n s X).app x = X.map (reflectionMapActive n s x) := rfl

lemma reflectionMap_natural {X Y : SplitDiagram SurfaceContexts C} (f : X ⟶ Y) :
    reflectionMap n s X ≫ ((reflectionFunctor_preservesCuts n).pull C).map ((atlasRestriction s).map f) =
      (atlasRestriction s).map f ≫ reflectionMap n s Y :=
  SplitDiagram.Hom.ext (funext fun x => f.natural (reflectionMapActive n s x))

def reflectionMapPost {X : SplitDiagram SurfaceContexts C} (p : X ⟶ X) :
    restrictToAtlas s X ⟶ (reflectionFunctor_preservesCuts n).pullObj (restrictToAtlas s X) :=
  reflectionMap n s X ≫ ((reflectionFunctor_preservesCuts n).pull C).map ((atlasRestriction s).map p)

lemma reflectionMapPost_app {X : SplitDiagram SurfaceContexts C} (p : X ⟶ X) (x) :
    (reflectionMapPost n s p).app x =
      X.map (reflectionMapActive n s x) ≫ p.app ((includeContexts s false).obj x) := rfl

lemma includeDisk_reflectionMap (k : A.Key) (X : SplitDiagram SurfaceContexts C) :
    ((includeDisk A k).pull C).map (reflectionMap n.withDisk s.withDisk X) =
      reflectionMap diskReflections diskAtlas_decomposable X := rfl

lemma includeDisk_reflectionMapPost (k : A.Key) {X : SplitDiagram SurfaceContexts C} (p : X ⟶ X) :
    ((includeDisk A k).pull C).map (reflectionMapPost n.withDisk s.withDisk p) =
      reflectionMapPost diskReflections diskAtlas_decomposable p := rfl

variable [Relative C]

abbrev restrictedAction (X : SplitDiagram SurfaceContexts C) :
    DerivedReflection n (restrictToAtlas s X) :=
  ho (reflectionMap n s X)

lemma reflectionAction_equivariant {X Y : SplitDiagram SurfaceContexts C} (f : X ⟶ Y) :
    ReflectionEquivariant (restrictedAction n s X) (restrictedAction n s Y)
      (ho ((atlasRestriction s).map f)) := by
  unfold ReflectionEquivariant restrictedAction
  rw [PreservesCuts.derivedPull_ho, ← ho_comp, ← ho_comp, reflectionMap_natural]

/-- Easing the use of strict bridges. -/
lemma ReflectionEquivariant.of_square {n : Reflections A} {X Y : SplitDiagram (AtlasContexts A) C}
    {x : X ⟶ (reflectionFunctor_preservesCuts n).pullObj X}
    {y : Y ⟶ (reflectionFunctor_preservesCuts n).pullObj Y} {f : X ⟶ Y}
    (h : f ≫ y = x ≫ ((reflectionFunctor_preservesCuts n).pull C).map f) :
    ReflectionEquivariant (ho x) (ho y) (ho f) := by
  unfold ReflectionEquivariant
  rw [PreservesCuts.derivedPull_ho, ← ho_comp, h, ho_comp]

lemma includeDirectLine_reflectionEquivariant (X : SplitDiagram SurfaceContexts C) :
    ReflectionEquivariant (signedAction (reflectedDiagram n s X)) (restrictedAction n s X)
      (ho (includeDirectLine n s X)) :=
  ReflectionEquivariant.of_square
    ((id_comp (reflectionMap n s X)).trans (comp_id _).symm)

lemma restrictedAction_restrictAction (k : A.Key) (X : SplitDiagram SurfaceContexts C) :
    restrictAction k (restrictedAction n.withDisk s.withDisk X) =
      restrictedAction diskReflections diskAtlas_decomposable X := by
  unfold restrictAction restrictedAction
  rw [PreservesCuts.derivedPull_ho, includeDisk_reflectionMap n s]

lemma reflectionMapPost_restrictAction (k : A.Key) {X : SplitDiagram SurfaceContexts C}
    (p : X ⟶ X) :
    restrictAction k (ho (reflectionMapPost n.withDisk s.withDisk p)) =
      ho (reflectionMapPost diskReflections diskAtlas_decomposable p) := by
  unfold restrictAction
  rw [PreservesCuts.derivedPull_ho, includeDisk_reflectionMapPost n s]

end Blades

abbrev reflectionContextsJetSlots (c : ReflectionSign) :=
  coefficientDiagram jetGroupSplitting (slotIndices (ReflectionContexts n)) (reflectionTwist n c)

section Runway
variable {I : Type u} [Category.{v} I] [HasProjections I]
  {J : Type u'} [Category.{v'} J] [HasProjections J]
  {F : I ⥤ J} (d : PreservesCuts F)
  {P N : Type} [Group P] [Group N] {S : DilationGroup P} {R : DilationGroup N}
  {h : PhaseMode}
  (B : GroupSplitting h S R) (L : SlotSystem J) (T : DilationCharacter J)

def restrictJetSlots :
    d.pullObj (coefficientDiagram B L T) ⟶ coefficientDiagram B (L.onCutPreserving d)
      (T.onCutPreserving d) :=
  splitDiagramHomOfEq (pull_coefficientDiagram d B L T)
    (fun x => 𝟙 ((coefficientDiagram B L T).obj (F.obj x))) (fun _ => rfl)

def extendJetSlots :
    coefficientDiagram B (L.onCutPreserving d) (T.onCutPreserving d) ⟶
      d.pullObj (coefficientDiagram B L T) :=
  splitDiagramHomOfEq (pull_coefficientDiagram d B L T).symm
    (fun x => 𝟙 ((coefficientDiagram B L T).obj (F.obj x))) (fun _ => rfl)

end Runway

variable (c : ReflectionSign)

def jetSlotsStreak :
    (includeDirect_preservesCuts n).pullObj (reflectionContextsJetSlots n c) ⟶ jetSlots A :=
  restrictJetSlots (includeDirect_preservesCuts n) jetGroupSplitting (slotIndices _) (reflectionTwist n c)

def jetSlotsBlur :
    jetSlots A ⟶ (includeDirect_preservesCuts n).pullObj (reflectionContextsJetSlots n c) :=
  extendJetSlots (includeDirect_preservesCuts n) jetGroupSplitting (slotIndices _) (reflectionTwist n c)

lemma jetSlotsStreak_blur : jetSlotsStreak n c ≫ jetSlotsBlur n c = 𝟙 _ :=
  SplitDiagram.Hom.ext (funext fun x => id_comp (𝟙 ((jetSlots A).obj x)))

lemma jetSlotsBlur_streak : jetSlotsBlur n c ≫ jetSlotsStreak n c = 𝟙 _ :=
  SplitDiagram.Hom.ext (funext fun x => id_comp (𝟙 ((jetSlots A).obj x)))

lemma jetSlotsBlur_iso : IsIso (jetSlotsBlur n c) :=
  ⟨jetSlotsStreak n c, jetSlotsBlur_streak .., jetSlotsStreak_blur ..⟩

def jetSlotsReflectionMap :
    jetSlots A ⟶ (reflectionFunctor_preservesCuts n).pullObj (jetSlots A) :=
  jetSlotsBlur n c ≫ signedReflection n (reflectionContextsJetSlots n c) ≫
    ((reflectionFunctor_preservesCuts n).pull DGCat).map (jetSlotsStreak n c)

abbrev jetSlotsReflectionAction : DerivedReflection n (jetSlots A) :=
  ho (jetSlotsReflectionMap n c)

lemma jetSlotsStreak_reflectionEquivariant :
    ReflectionEquivariant (signedAction (reflectionContextsJetSlots n c))
      (jetSlotsReflectionAction n c) (ho (jetSlotsStreak n c)) :=
  ReflectionEquivariant.of_square (x := signedReflection n (reflectionContextsJetSlots n c)) (by
    rw [jetSlotsReflectionMap, ← assoc, jetSlotsStreak_blur, id_comp])

lemma jetSlotsBlur_reflectionEquivariant :
    ReflectionEquivariant (jetSlotsReflectionAction n c)
      (signedAction (reflectionContextsJetSlots n c)) (ho (jetSlotsBlur n c)) :=
  ReflectionEquivariant.of_square (y := signedReflection n (reflectionContextsJetSlots n c)) (by
    rw [jetSlotsReflectionMap, assoc, assoc, ← Functor.map_comp, jetSlotsStreak_blur]
    exact congrArg (jetSlotsBlur n c ≫ ·) (comp_id (signedReflection n (reflectionContextsJetSlots n c))).symm)

def ReflectionSign.unit : ℂˣ := ⟨c.scalar, c.scalar, c.square_one, c.square_one⟩

abbrev SurfaceContexts.reflectedJets : SurfaceContexts.jetPaths ⟶ SurfaceContexts.jetPaths :=
  scaleDiagram jetGroupSplitting SurfaceContexts.pathGroupoids (.none _) c.unit

def reflectJetPaths : jetPaths s ⟶ (reflectionFunctor_preservesCuts n).pullObj (jetPaths s) :=
  reflectionMapPost n s (SurfaceContexts.reflectedJets c)

abbrev jetReflection : DerivedReflection n (jetPaths s) :=
  ho (reflectJetPaths n s c)

lemma reflectJetPaths_app (x) :
    (reflectJetPaths n s c).app x =
      (functionSystem _).mapCategoryScaled jetGroupSplitting
        (SurfaceContexts.pathGroupoids.forwardMap (reflectionMapActive n s x))
        (AllowedScaling.all c.unit.ne_zero) :=
  (reflectionMapPost_app n s (SurfaceContexts.reflectedJets c) x).trans
    (map_scaleDiagram jetGroupSplitting SurfaceContexts.pathGroupoids c.unit
        (reflectionMapActive n s x))

section Rise
variable {I : Type u} [Category.{v} I] [HasProjections I]
  {J : Type u'} [Category.{v'} J] [HasProjections J]
  {F : I ⥤ J} (d : PreservesCuts F)
  {P N : Type} [Group P] [Group N] {S : DilationGroup P} {R : DilationGroup N}
  {h : PhaseMode} {T : DilationCharacter J}
  (B : GroupSplitting h S R) (E : PresentationDiagram J) (z : NowhereZero T)

def extendActionDiagram :
    functionDiagram B (E.pull d) (z.pullback d) ⟶
    d.pullObj (functionDiagram B E z) :=
  splitDiagramHomOfEq (GroupoidSystem.weightedDGDiagram_pull (functionSystem S) B E
      (functionSystem_monoidal S) (z.allowedScaling S) d).symm
    (fun x => 𝟙 ((functionSystem S).dgCategory B (E.presentedGroupoid (F.obj x)))) (fun _ => rfl)

lemma spout_project_app (x) :
    (toFunctionDiagram B (E.pull d) (z.pullback d)).app x =
    (toFunctionDiagram B E z).app (F.obj x) := rfl

lemma spout_pull :
    toFunctionDiagram B (E.pull d) (z.pullback d) ≫ extendActionDiagram d B E z =
      extendJetSlots d B E.toSlotSystem T ≫
      (d.pull DGCat).map (toFunctionDiagram B E z) :=
  SplitDiagram.Hom.ext (funext fun x =>
    ((comp_id ((toFunctionDiagram B (E.pull d) (z.pullback d)).app x)).trans
      (spout_project_app d B E z x)).trans
      (id_comp ((toFunctionDiagram B E z).app (F.obj x))).symm)

end Rise

abbrev reflectionContextsJetPaths :=
  functionDiagram jetGroupSplitting (reflectedPathGroupoids n s) (reflectionTwist_nonzero n c)

abbrev reflectedCospan :
    ComparisonCospan (reflectionContextsJetPaths n s c) (reflectionContextsJetSlots n c) :=
  jetCospanOfSlotMap (reflectionTwist_nonzero n c) (forgetReflectedPaths n s)

def jetPathsStep :
    jetPaths s ⟶ (includeDirect_preservesCuts n).pullObj (reflectionContextsJetPaths n s c) :=
  restrictPaths s jetGroupSplitting ≫
    extendActionDiagram (includeDirect_preservesCuts n) jetGroupSplitting (reflectedPathGroupoids n s)
      (reflectionTwist_nonzero n c)

lemma jetPathsStep_app (x) :
    (jetPathsStep n s c).app x = 𝟙 ((jetPaths s).obj x) :=
  id_comp (𝟙 ((jetPaths s).obj x))

lemma reflectionContextsJetPaths_turn (x : AtlasContexts A) :
    (reflectionContextsJetPaths n s c).map (active_turn n x) =
      (reflectJetPaths n s c).app x :=
  Eq.trans
    ((functionSystem _).weightedDGDiagram_map jetGroupSplitting (reflectedPathGroupoids n s)
        (functionSystem_monoidal _)
      ((reflectionTwist_nonzero n c).allowedScaling _) (active_turn n x))
    (reflectJetPaths_app n s c x).symm

private lemma sq_self {C : Type u} [Category.{v} C] {X : C}
    {u v g h : X ⟶ X}
    (eu : u = 𝟙 _) (ev : v = 𝟙 _) (e : h = g) :
    u ≫ h = g ≫ v := by
  rw [eu, ev, e, id_comp, comp_id]

lemma jetPathsStep_square :
    jetPathsStep n s c ≫ signedReflection n (reflectionContextsJetPaths n s c) =
      reflectJetPaths n s c ≫ ((reflectionFunctor_preservesCuts n).pull DGCat).map (jetPathsStep n s c) :=
  SplitDiagram.Hom.ext (funext fun x =>
    sq_self (jetPathsStep_app n s c x) (jetPathsStep_app n s c ((reflectionFunctor n).obj x))
      (reflectionContextsJetPaths_turn n s c x))

lemma jetPathsStep_reflectionEquivariant :
    ReflectionEquivariant (jetReflection n s c) (signedAction (reflectionContextsJetPaths n s c))
      (ho (jetPathsStep n s c)) :=
  ReflectionEquivariant.of_square (jetPathsStep_square n s c)

abbrev directCospan :=
  (reflectedCospan n s c).map ((includeDirect_preservesCuts n).homotopical_pull DGCat)

def includeDirectSlots :
    (jetCospan s).apex ⟶ (directCospan n s c).apex :=
  extendActionDiagram (includeDirect_preservesCuts n) jetGroupSplitting
    (discreteSlots (ReflectionContexts n)) (reflectionTwist_nonzero n c)

private lemma id_comp_reassoc {C : Type u} [Category.{v} C] {X Y : C} (a : X ⟶ Y) :
    (𝟙 _ ≫ a) ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ a := by
  rw [comp_id, id_comp (𝟙 _)]

lemma includeDirectSlots_left :
    (jetCospan s).left ≫ includeDirectSlots n s c =
      jetPathsStep n s c ≫ (directCospan n s c).left :=
  SplitDiagram.Hom.ext (funext fun x =>
    id_comp_reassoc ((functionSystem _).mapCategory jetGroupSplitting ((forgetPaths s).away x)))

lemma includeDirectSlots_right :
    (jetCospan s).right ≫ includeDirectSlots n s c =
      jetSlotsBlur n c ≫ (directCospan n s c).right :=
  spout_pull (includeDirect_preservesCuts n) jetGroupSplitting (discreteSlots (ReflectionContexts n))
    (reflectionTwist_nonzero n c)

lemma reflectedCospan_square :
    (jetCospan s).send ≫ ho (jetSlotsBlur n c) =
      ho (jetPathsStep n s c) ≫
        ((reflectedCospan n s c).map ((includeDirect_preservesCuts n).homotopical_pull DGCat)).send :=
  ComparisonCospan.square (jetCospan s) (directCospan n s c) _ _ _
    (includeDirectSlots_left n s c) (includeDirectSlots_right n s c)

lemma jetCospan_equivariant :
    ReflectionEquivariant (jetReflection n s c) (jetSlotsReflectionAction n c)
      (jetCospan s).send := by
  have h :=
    ReflectionEquivariant.comp _ _ _ (jetPathsStep_reflectionEquivariant n s c)
      (ComparisonCospan.reflectionContexts n (reflectedCospan n s c))
  rw [← reflectedCospan_square n s c] at h
  have e := ReflectionEquivariant.comp _ _ _ h (jetSlotsStreak_reflectionEquivariant n c)
  rwa [assoc, ← ho_comp, jetSlotsBlur_streak, ho_id, comp_id] at e

abbrev compareJetMap : (frameCospan s .lifted).apex ⟶ (jetCospan s).apex :=
  extendFrame jetGroupSplitting (discreteSlots (AtlasContexts A)) (.none _)

abbrev compareErasure (h : PhaseMode) :
    (frameCospan s h).apex ⟶ (frameCospan s .bare).apex :=
  forgetLabels h (discreteSlots (AtlasContexts A)) (.none _)

private lemma peak_square_app {I : Type u} [Category.{v} I] [HasProjections I]
    {X Y Z W : SplitDiagram I DGCat} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ W} {d : W ⟶ Z}
    (e : a ≫ b = c ≫ d) (x : I) :
    (𝟙 _ ≫ a.app x) ≫ b.app x = c.app x ≫ (𝟙 _ ≫ d.app x) := by
  rw [id_comp, id_comp]
  exact congrArg (fun f : X ⟶ Z => f.app x) e

lemma compareJetMap_left :
    (frameCospan s .lifted).left ≫ compareJetMap s =
      jetPathMap s ≫ (jetCospan s).left :=
  SplitDiagram.Hom.ext (funext fun x =>
    peak_square_app (extendFrame_mapDiagram (forgetPaths s) (.none _) jetGroupSplitting) x)

lemma compareJetMap_right :
    (frameCospan s .lifted).right ≫ compareJetMap s =
      jetSlotMap A ≫ (jetCospan s).right :=
  coefficientSquare jetGroupSplitting (discreteSlots (AtlasContexts A)) (.none _)

lemma jetCospan_jetSlotMap :
    ho (jetPathMap s) ≫ (jetCospan s).send =
      (frameCospan s .lifted).send ≫ ho (jetSlotMap A) :=
  ((frameCospan s .lifted).square (jetCospan s) _ _ _
    (compareJetMap_left s) (compareJetMap_right s)).symm

lemma compareErasure_left (h : PhaseMode) :
    (frameCospan s h).left ≫ compareErasure s h =
      forgetPhase s h ≫ (frameCospan s .bare).left :=
  SplitDiagram.Hom.ext (funext fun x =>
    peak_square_app (forgetLabels_mapDiagram (forgetPaths s) (.none _) h) x)

lemma compareErasure_right (h : PhaseMode) :
    (frameCospan s h).right ≫ compareErasure s h =
      forgetPhaseSlots A h ≫ (frameCospan s .bare).right :=
  forgetLabels_sq h (discreteSlots (AtlasContexts A)) (.none _)

lemma frameCospan_forgetPhaseSlots (h : PhaseMode) :
    ho (forgetPhase s h) ≫ (frameCospan s .bare).send =
      (frameCospan s h).send ≫ ho (forgetPhaseSlots A h) :=
  ((frameCospan s h).square (frameCospan s .bare) _ _ _
    (compareErasure_left s h) (compareErasure_right s h)).symm

abbrev reflectionContextsFrameSlots (h : PhaseMode) :=
  wordDiagram h (slotIndices (ReflectionContexts n))

abbrev reflectedJetMap : reflectionContextsFrameSlots n .lifted ⟶ reflectionContextsJetSlots n c :=
  includeWords jetGroupSplitting (slotIndices (ReflectionContexts n)) (reflectionTwist n c)

section Strip
variable {I : Type u} [Category.{v} I] [HasProjections I]
  {J : Type u'} [Category.{v'} J] [HasProjections J]
  {F : I ⥤ J} (d : PreservesCuts F)

def frameSlotsStrip (h : PhaseMode) (L : SlotSystem J) :
    d.pullObj (wordDiagram h L) ⟶ wordDiagram h (L.onCutPreserving d) :=
  splitDiagramHomOfEq (pull_wordDiagram d h L)
    (fun x => 𝟙 ((wordDiagram h L).obj (F.obj x))) (fun _ => rfl)

def frameSlotsStripBack (h : PhaseMode) (L : SlotSystem J) :
    wordDiagram h (L.onCutPreserving d) ⟶ d.pullObj (wordDiagram h L) :=
  splitDiagramHomOfEq (pull_wordDiagram d h L).symm
    (fun x => 𝟙 ((wordDiagram h L).obj (F.obj x))) (fun _ => rfl)

variable {P N : Type} [Group P] [Group N] {S : DilationGroup P} {R : DilationGroup N}
  {h : PhaseMode} (B : GroupSplitting h S R) (L : SlotSystem J) (T : DilationCharacter J)

lemma dip_pull :
    (d.pull DGCat).map (includeWords B L T) ≫ restrictJetSlots d B L T =
      frameSlotsStrip d h L ≫ includeWords B (L.onCutPreserving d) (T.onCutPreserving d) :=
  SplitDiagram.Hom.ext (funext fun x =>
    (comp_id ((includeWords B L T).app (F.obj x))).trans
      (id_comp _).symm)

end Strip

variable (h : PhaseMode)

def frameSlotsStreak :
    (includeDirect_preservesCuts n).pullObj (reflectionContextsFrameSlots n h) ⟶ frameSlots A h :=
  frameSlotsStrip (includeDirect_preservesCuts n) h (slotIndices _)

def frameSlotsBlur :
    frameSlots A h ⟶ (includeDirect_preservesCuts n).pullObj (reflectionContextsFrameSlots n h) :=
  frameSlotsStripBack (includeDirect_preservesCuts n) h (slotIndices _)

lemma frameSlotsStreak_blur : frameSlotsStreak n h ≫ frameSlotsBlur n h = 𝟙 _ :=
  SplitDiagram.Hom.ext (funext fun x => id_comp (𝟙 ((frameSlots A h).obj x)))

lemma frameSlotsBlur_streak : frameSlotsBlur n h ≫ frameSlotsStreak n h = 𝟙 _ :=
  SplitDiagram.Hom.ext (funext fun x => id_comp (𝟙 ((frameSlots A h).obj x)))

lemma frameSlotsStreak_iso : IsIso (frameSlotsStreak n h) :=
  ⟨frameSlotsBlur n h, frameSlotsStreak_blur .., frameSlotsBlur_streak ..⟩

lemma jetSlotsStreak_jetSlotMap :
    ((includeDirect_preservesCuts n).pull DGCat).map (reflectedJetMap n c) ≫ jetSlotsStreak n c =
      frameSlotsStreak n .lifted ≫ jetSlotMap A :=
  dip_pull (includeDirect_preservesCuts n) jetGroupSplitting (slotIndices _) (reflectionTwist n c)

variable (x : AtlasContexts A)

/-! ## Disk equivalences -/

variable {h}
variable {P N : Type} [Group P] [Group N] {S : DilationGroup P} {R : DilationGroup N}

def InvariantUnderEquivalence (B : GroupSplitting h S R) : Prop :=
  ∀ ⦃X Y : PresentedGroupoid⦄ (F : X.V ⥤ Y.V) [F.IsEquivalence],
    WeakEq ((functionSystem S).mapCategory B F)

lemma restrictPaths_we (B : GroupSplitting h S R) : WeakEq (restrictPaths s B) :=
  fun _ => WeakEq.id _

lemma gush_forgetPaths_we (B : GroupSplitting h S R) (e : InvariantUnderEquivalence B) :
    WeakEq (mapDiagram B (.none _) (forgetPaths diskAtlas_decomposable)) := by
  intro y
  let m := forgetPaths diskAtlas_decomposable
  have : (m.away y).IsEquivalence := forgetPaths_disk y
  exact e (m.away y)

lemma jetCospan_we (e : InvariantUnderEquivalence jetGroupSplitting) :
    WeakEq (jetCospan diskAtlas_decomposable).left :=
  (restrictPaths_we diskAtlas_decomposable jetGroupSplitting).comp
    (gush_forgetPaths_we jetGroupSplitting e)

variable (h)

lemma frameCospan_we (e : InvariantUnderEquivalence (frameGroupSplitting h)) :
    WeakEq (frameCospan diskAtlas_decomposable h).left :=
  (restrictPaths_we diskAtlas_decomposable (frameGroupSplitting h)).comp
    (gush_forgetPaths_we (frameGroupSplitting h) e)

lemma frameCospan_iso (e : InvariantUnderEquivalence (frameGroupSplitting h)) :
    IsIso (frameCospan diskAtlas_decomposable h).send :=
  (frameCospan diskAtlas_decomposable h).iso (frameCospan_we h e)

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open AtlasComparison OAI.CategoryTheory.DG.SplitDiagram Skein.EnhancedSewing
  OAI.CategoryTheory.GroupoidCoefficients
attribute [local instance] DGCat.relativeDK

abbrev jetPathsFingertip : Pointing SurfaceContexts.jetPaths :=
  functionGenerators jetGroupSplitting SurfaceContexts.pathGroupoids (.none _)

abbrev framePathsFingertip : Pointing (SurfaceContexts.framePaths .lifted) :=
  functionGenerators (frameGroupSplitting .lifted) SurfaceContexts.pathGroupoids (.none _)

variable {A : Atlas} (s : A.Decomposable) (n : Reflections A)
variable {F G : ProductChart} (t : F.Decomposable) (v : G.Decomposable)

set_option maxRecDepth 4000
set_option maxHeartbeats 70000

lemma jetPaths_toe (f : FiberEmbedding F.surface G.surface) :
    jetPathsFingertip.endAlgebra.map (SurfaceContexts.active_placement t v f) =
      FunctionAlgebra.send jetGroupSplitting (SurfaceContexts.placementPaths t v f) :=
  FunctionAlgebra.map_eq_unscaled jetGroupSplitting SurfaceContexts.pathGroupoids _

lemma framePaths_jetPathMap [HasInitialNullary SurfaceContexts] (b : SurfaceContexts) :
    (framePathsFingertip.endAlgebraMap jetPathsFingertip SurfaceContexts.jetPathMap).app b =
      FunctionAlgebra.extendGroup jetGroupSplitting (SurfaceContexts.pathGroupoids.presentedGroupoid
          b) :=
  FunctionAlgebra.sift_extendFrame jetGroupSplitting SurfaceContexts.pathGroupoids (.none _) b

open OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.GroupoidCoefficients.DiagramGenerators

lemma changeComparison_eq_endAlgebraMap {X : SplitDiagram SurfaceContexts DGCat} (x : Pointing X)
    (a : restrictToAtlas s X ⟶ (reflectionFunctor_preservesCuts n).pullObj (restrictToAtlas s X)) (i : AtlasContexts A)
    (f : markedCategory x ((includeContexts s false).obj i) ⟶ markedCategory x
        ((includeContexts s false).obj i))
    (e : a.app i = f.underlying) :
    changeComparison n (x.pull (atlasInclusion s)) (ho a) i = ho (IndexedDG.endAlgebra.map f) := by
  let y := x.pull (atlasInclusion s)
  rw [swirl_ho]
  exact congrArg (fun g => ho (IndexedDG.endAlgebra.map g))
    (show mapPointed y (y.pull (reflectionFunctor_preservesCuts n)) a i = f from IndexedDG.ext e)

lemma reflectContext_sphere (l : A.Label) :
    reflectContext n s (AtlasContexts.singleContext A l) = SurfaceContexts.placement (s l) (s l)
      (n l).reflection :=
  (reflectContext_reflectionArrow ..).trans (SurfaceContexts.up_reflectionArrow ..)

lemma swirl_reflectionMap {X : SplitDiagram SurfaceContexts DGCat} (x : Pointing X) (l : A.Label) :
    changeComparison n (x.pull (atlasInclusion s)) (restrictedAction n s X)
      (AtlasContexts.singleContext A l) =
      ho (x.endAlgebra.map (SurfaceContexts.active_placement (s l) (s l) (n l).reflection)) :=
  changeComparison_eq_endAlgebraMap _ _ x _ _ (acyclicQuotient _ _) (by simp only [reflectionMap_app, reflectContext_sphere]; rfl)

lemma swirl_jetReflection (l : A.Label) (c : ReflectionSign) :
    changeComparison n (jetPathsFingertip.pull (atlasInclusion s)) (jetReflection n s c)
      (AtlasContexts.singleContext A l) =
      (ho (FunctionAlgebra.mapScaled jetGroupSplitting (SurfaceContexts.placementPaths (s l) (s l)
              (n l).reflection) c.unit) :) :=
  (changeComparison_eq_endAlgebraMap s n jetPathsFingertip (reflectJetPaths n s c) (AtlasContexts.singleContext A l)
    ((functionSystem _).mapCategoryScaledMarkedCategory jetGroupSplitting
        (SurfaceContexts.placementPaths (s l) (s l) (n l).reflection)
    (AllowedScaling.all c.unit.ne_zero)) (by simp only [reflectJetPaths_app,reflectContext_sphere]; rfl) :)

end Holonomy

end

end OAI.Geometry.ExoticSphere

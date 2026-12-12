import OAI.CategoryTheory.GroupoidCoefficients.GroupoidSystems
import OAI.Geometry.ExoticSphere.Holonomy.RestrictionIsomorphisms
import OAI.Geometry.ExoticSphere.Holonomy.SlotGroupoids

/-!
Paths and discrete slots give two models of placement contexts. A signed placement factors through
reflections of its source slots.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category
open OAI.CategoryTheory.GroupoidCoefficients OAI.RepresentationTheory.Graded

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 50000

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]

abbrev slotIndices (J : Type u) [Category.{v} J] [HasProjections J] :=
  SlotSystem.slots J

abbrev discreteSlots (J : Type u) [Category.{v} J] [HasProjections J] :=
  PresentationDiagram.discrete (slotIndices J)

namespace SlotGroupoids

variable (S : SlotGroupoids J)

def family : PresentationDiagram J where
  toSlotSystem := S.locations
  groupoid x := (S.sumFiber x).groupoid
  generators x := (S.sumFiber x).generators
  free x := (S.sumFiber x).free
  along := S.activeTransport
  project := S.inertTransport
  loc_along := S.partialTransport_activeTransport
  loc_project := S.partialTransport_inertTransport
  along_id := S.activeTransport_id
  project_id := S.inertTransport_id
  along_comp := S.activeTransport_comp
  project_comp := S.inertTransport_comp
  rectangle := S.square
  project_full hp := inferInstanceAs (S.inertTransport hp).Full
  project_faithful hp := inferInstanceAs (S.inertTransport hp).Faithful
  cosieve hp := fun {t s} => S.cosieve hp t s

def slotProjection : S.locations.Hom (slotIndices J) where
  app _ t := t.1
  natural := by
    intro x y f t
    rcases t with ⟨i, a⟩
    change slotMap f i = (S.partialTransport f ⟨i, a⟩).map _
    cases e : slotMap f i with
    | none => rw [S.partialTransport_none e]; rfl
    | some j => rw [S.partialTransport_some e]; rfl

def projectSlots : S.family.Hom (discreteSlots J) :=
  PresentationDiagram.slots S.slotProjection

end SlotGroupoids

variable {A : Atlas}

abbrev contextGroupoids (g : Bool) (s : A.Decomposable) : PresentationDiagram (AtlasContexts A g) :=
  (AtlasContexts.slotGroupoids g s).family

abbrev pathGroupoids (s : A.Decomposable) := contextGroupoids false s

abbrev forgetPaths (s : A.Decomposable) : (pathGroupoids s).Hom (discreteSlots (AtlasContexts A)) :=
  (AtlasContexts.slotGroupoids false s).projectSlots

theorem forgetPaths_disk (x : AtlasContexts diskAtlas) :
    ((forgetPaths diskAtlas_decomposable).app x).IsEquivalence :=
  x.slotProjection_diskAtlas

variable (n : Reflections A)

theorem allowFlip_preservesCuts : PreservesCuts (allowFlip n) :=
  (allowFlipTrim n).preservesSlots.toPreservesCuts

abbrev reflectedPathGroupoids (s : A.Decomposable) :=
  (contextGroupoids true s).pull (allowFlip_preservesCuts n)

def forgetReflectedPaths (s : A.Decomposable) :
    (reflectedPathGroupoids n s).Hom (discreteSlots (ReflectionContexts n)) :=
  PresentationDiagram.slots {
    app x v := v.1
    natural := by
      intro x y f v
      change slotMap f v.1 = _
      exact ((reflectedArrow_wire _ _ _ _).symm.trans
        ((AtlasContexts.slotGroupoids true s).slotProjection.natural ((allowFlip n).map f) v))
  }

/-! A span with right leg `WeakEq`. -/
section
universe u₁ v₁
variable {C : Type u} [Category.{v} C] [Relative C]
         {D : Type u₁} [Category.{v₁} D] [Relative D]

structure ComparisonCospan (x y : C) where
  apex : C
  left : x ⟶ apex
  right : y ⟶ apex
  right_we : WeakEq right

namespace ComparisonCospan
variable {x y t z : C} (a : ComparisonCospan x y) (b : ComparisonCospan t z)

def send : DerivedHom x y :=
  have := a.right_we.isIso
  ho a.left ≫ inv (ho a.right)

lemma ofBasePhase : a.send ≫ ho a.right = ho a.left := by
  have := a.right_we.isIso
  rw [send, assoc, IsIso.inv_hom_id, comp_id]

lemma square (f : x ⟶ t) (g : y ⟶ z) (k : a.apex ⟶ b.apex)
    (hl : a.left ≫ k = f ≫ b.left) (hr : a.right ≫ k = g ≫ b.right) :
    a.send ≫ ho g = ho f ≫ b.send := by
  have := b.right_we.isIso
  rw [← cancel_mono (ho b.right), assoc, assoc, b.ofBasePhase,
    ← ho_comp g, ← hr, ho_comp, ← assoc, a.ofBasePhase,
    ← ho_comp, hl, ho_comp]

lemma iso (w : WeakEq a.left) : IsIso a.send := by
  have := a.right_we.isIso
  have := w.isIso
  unfold send
  infer_instance

variable {F : C ⥤ D} (d : Homotopical F)

def map : ComparisonCospan (F.obj x) (F.obj y) where
  apex := F.obj a.apex
  left := F.map a.left
  right := F.map a.right
  right_we := d a.right_we

lemma send_map : (a.map d).send = d.map a.send := by
  have := (a.map d).right_we.isIso
  rw [← cancel_mono (ho (a.map d).right), ofBasePhase]
  change ho (F.map a.left) = _ ≫ ho (F.map a.right)
  rw [← d.map_ho, ← d.map_ho, ← d.map_comp, ofBasePhase]

end ComparisonCospan
end

lemma ComparisonCospan.reflectionContexts {C : Type u} [Category.{v} C] [Relative C]
    [MonoidalCategory C] [SymmetricCategory C]
    {X Y : SplitDiagram (ReflectionContexts n) C} (a : ComparisonCospan X Y) :
    ReflectionEquivariant (signedAction X) (signedAction Y)
      (a.map ((includeDirect_preservesCuts n).homotopical_pull C)).send := by
  rw [ComparisonCospan.send_map]
  exact reflectionContexts_reflectionEquivariant a.send

structure ReflectionSign where
  scalar : ℂ
  square_one : scalar * scalar = 1

def reflectionTwist (c : ReflectionSign) : DilationCharacter (ReflectionContexts n) where
  val f := if ReflectionContexts.flip f then c.scalar else 1
  mul f g := by
    change (if ReflectionContexts.flip f ^^ ReflectionContexts.flip g then c.scalar else 1) = _
    cases ReflectionContexts.flip f <;> cases ReflectionContexts.flip g <;> simp [c.square_one]
  proj h := by rw [ReflectionContexts.flip_proj h]; rfl

open Skein.EnhancedSewing
attribute [local instance] DGCat.relativeDK

lemma reflectionTwist_nonzero (c : ReflectionSign) : NowhereZero (reflectionTwist n c) := by
  have h : c.scalar ≠ 0 := by
    intro e
    have := c.square_one
    rw [e, zero_mul] at this
    exact zero_ne_one this
  intro _ _ _
  unfold reflectionTwist
  dsimp only
  split
  · exact h
  · exact one_ne_zero

section

variable {T : DilationCharacter J} (z : NowhereZero T) {E : PresentationDiagram J}

def jetCospanOfSlotMap (q : E.Hom (discreteSlots J)) :
    ComparisonCospan (functionDiagram jetGroupSplitting E z) (coefficientDiagram jetGroupSplitting
        (slotIndices J) T) where
  apex := functionDiagram jetGroupSplitting (discreteSlots J) z
  left := mapDiagram jetGroupSplitting z q
  right := toFunctionDiagram jetGroupSplitting (discreteSlots J) z
  right_we := toFunctionDiagram_weakEquiv jetGroupSplitting (slotIndices J) z

end

def DecomposableCharts (_p : Topology.Prismᵒᵖ) : Type 1 := { F : ProductChart // F.Decomposable }

instance {p} : SubstitutionSystem.{0} (DecomposableCharts p) where
  Term x l := DisjointFamily p.unop true (fun i => (x.color i).1) l.1
  used s := s.support
  var _ i := DisjointFamily.var _ i
  sub := DisjointFamily.sub
  used_var _ _ := rfl
  used_sub _ _ _ := rfl
  var_sub := DisjointFamily.var_sub
  sub_vars := DisjointFamily.sub_vars
  sub_sub := DisjointFamily.sub_sub
  restrictSupport _ {_} r hr _ t h _ := DisjointFamily.existsUnique_restriction t r hr h _

instance : IndexedSubstitution DecomposableCharts where
  carry _ l := l
  rename r := {
    term s := DisjointFamily.pull s r.unop
    support _ := rfl
    variable_eq _ _ := DisjointFamily.var_pull ..
    substitution _ _ _ _ := DisjointFamily.sub_pull ..
  }
  id_act _ := rfl
  comp_act _ _ := rfl

abbrev SurfaceContexts := TotalContext DecomposableCharts

variable (s : A.Decomposable)

def includeAtlas (g) : IndexedSubstitution.Map (AtlasLabels A g) DecomposableCharts (𝟭 _) where
  send _ l := ⟨A.productChart l, s l⟩
  map _ := {
    term t := {
      support := t.support
      atVar := t.atVar
      disjointImages := t.disjointImages
      ok _ _ h := by cases h
    }
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

abbrev includeContexts (g) : AtlasContexts A g ⥤ SurfaceContexts :=
  (includeAtlas s g).totalMap

theorem up_preservesCuts (g) : PreservesCuts (includeContexts s g) :=
  (includeAtlas s g).strictOnSlots.preservesSlots.toPreservesCuts

abbrev atlasInclusion : PreservesCuts (includeContexts s false) := up_preservesCuts s false

namespace SurfaceContexts
variable {x y z : SurfaceContexts}

abbrev productChart (x : SurfaceContexts) (i : x.fiber.Pos) : ProductChart :=
  (x.fiber.color i).1

abbrev surfacePathGroupoid (x : SurfaceContexts) (i : x.fiber.Pos) :=
  SurfacePathGroupoid x.base.unop (x.productChart i)

abbrev disjointFamily (f : x ⟶ y) (j) :
    DisjointFamily y.base.unop true x.productChart (y.productChart j) :=
  f.fiber.term j

lemma hits {f : x ⟶ y} {i j} (r : slotMap f i = some j) :
    i ∈ (disjointFamily f j).support :=
  (TermContext.slotMap_some_iff f.fiber i j).mp r

abbrev embeddingFamily (f : x ⟶ y) {i j} (r : slotMap f i = some j) :=
  (disjointFamily f j).atVar i (hits r)

abbrev pushPath (f : x ⟶ y) {i j} (r : slotMap f i = some j) :
    x.surfacePathGroupoid i ⥤ y.surfacePathGroupoid j :=
  (embeddingFamily f r).groupoidMap f.base.unop

lemma pushPath_comp {f : x ⟶ y} {g : y ⟶ z} {i j k}
    (r : slotMap f i = some j) (q : slotMap g j = some k)
    (p : slotMap (f ≫ g) i = some k) :
    pushPath (f ≫ g) p = pushPath f r ⋙ pushPath g q := by
  have af : DisjointFamily.Clear (fun j => disjointFamily f j) := f.fiber.apart
  have b :
      embeddingFamily (f ≫ g) p = ((embeddingFamily f r).pull g.base.unop).comp
        (embeddingFamily g q) :=
    DisjointFamily.at_sub (s := disjointFamily g k)
      (v := fun j => (disjointFamily f j).pull g.base.unop)
      (a := af) (hits q) (hits r) _
  rw [pushPath, b]
  exact (EmbeddingFamily.thread_comp ..).symm

lemma rev {f : x ⟶ y} (h : Projects f) {i j} (r : slotMap f i = some j) :
    Holonomy.Reversible (pushPath f r) := by
  rcases h with ⟨_, ⟨k, hk⟩⟩
  have e : i = k j := hits r
  subst i
  have a : pushPath _ r = 𝟭 _ := EmbeddingFamily.thread_id
  rw [a]; exact ⟨𝟭 _, rfl, rfl⟩

def slotGroupoids : SlotGroupoids SurfaceContexts where
  fiber x := x.surfacePathGroupoid
  tame x i := ((x.fiber.color i).2.tame).equivalence (MappingGroupoid.constantFunctor _ _)
  send := pushPath
  send_id _ := EmbeddingFamily.thread_id
  send_comp r q := pushPath_comp r q _
  reversal := rev

abbrev pathGroupoids := slotGroupoids.family

abbrev forgetPaths : SurfaceContexts.pathGroupoids.Hom (discreteSlots SurfaceContexts) :=
  slotGroupoids.projectSlots

end SurfaceContexts

section
variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C]

abbrev atlasRestriction (s : A.Decomposable) :
    SplitDiagram SurfaceContexts C ⥤ SplitDiagram (AtlasContexts A) C :=
  (atlasInclusion s).pull C

abbrev restrictToAtlas (s : A.Decomposable) (X : SplitDiagram SurfaceContexts C) :
    SplitDiagram (AtlasContexts A) C :=
  (atlasInclusion s).pullObj X

end

abbrev SurfaceContexts.framePaths (h : PhaseMode) :=
  frameDiagram h SurfaceContexts.pathGroupoids (NowhereZero.none _)

abbrev SurfaceContexts.jetPaths :=
  functionDiagram jetGroupSplitting SurfaceContexts.pathGroupoids (NowhereZero.none _)

abbrev SurfaceContexts.jetPathMap : SurfaceContexts.framePaths .lifted ⟶ SurfaceContexts.jetPaths :=
  extendFrame jetGroupSplitting SurfaceContexts.pathGroupoids (NowhereZero.none _)

abbrev SurfaceContexts.forgetPhase (h : PhaseMode) :
    SurfaceContexts.framePaths h ⟶ SurfaceContexts.framePaths .bare :=
  forgetLabels h SurfaceContexts.pathGroupoids (NowhereZero.none _)

abbrev framePaths (s : A.Decomposable) (h : PhaseMode) :=
  restrictToAtlas s (SurfaceContexts.framePaths h)

abbrev jetPaths (s : A.Decomposable) := restrictToAtlas s SurfaceContexts.jetPaths

abbrev jetPathMap : framePaths s .lifted ⟶ jetPaths s :=
  (atlasRestriction s).map SurfaceContexts.jetPathMap

abbrev forgetPhase (h : PhaseMode) : framePaths s h ⟶ framePaths s .bare :=
  (atlasRestriction s).map (SurfaceContexts.forgetPhase h)

abbrev frameSlots (A : Atlas) (h : PhaseMode) := wordDiagram h (slotIndices (AtlasContexts A))

abbrev jetSlots (A : Atlas) :=
  coefficientDiagram jetGroupSplitting (slotIndices (AtlasContexts A)) (DilationCharacter.none _)

abbrev jetSlotMap (A : Atlas) : frameSlots A .lifted ⟶ jetSlots A :=
  includeWords jetGroupSplitting (slotIndices _) (DilationCharacter.none _)

abbrev forgetPhaseSlots (A : Atlas) (h : PhaseMode) : frameSlots A h ⟶ frameSlots A .bare :=
  wordDiagramErase _ _

section

universe u₁ v₁
variable {I : Type u₁} [Category.{v₁} I] [HasProjections I]
variable {F : I ⥤ J} (d : PreservesCuts F)
variable {P N : Type} [Group P] [Group N]
  {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {T : DilationCharacter J}
variable (D : GroupoidSystem S) (B : GroupSplitting h S R)
  (E : PresentationDiagram J) (k : D.Monoidal) (w : D.AllowsScaling T)

def splitDiagramHomOfEq {X Y : SplitDiagram I DGCat} (e : X = Y)
    (v : (x : I) → X.obj x ⟶ Y.obj x)
    (h : ∀ x, v x = eqToHom (congrArg (fun Z : SplitDiagram I DGCat => Z.obj x) e)) :
    X ⟶ Y where
  app := v
  natural _ := by subst Y; simp only [h,eqToHom_refl,comp_id, id_comp]
  unit _ := by subst Y; simp only [h,eqToHom_refl,id_comp]
  split _ := by subst Y; simp [h]

def restrictActionDiagram :
    d.pullObj (D.weightedDGDiagram B E k w) ⟶
      D.weightedDGDiagram B (E.pull d) k (D.allowsOn w d) :=
  splitDiagramHomOfEq (GroupoidSystem.weightedDGDiagram_pull D B E k w d) (fun x =>
      𝟙 (D.dgCategory B (E.presentedGroupoid (F.obj x)))) (fun _ => rfl)

end

def restrictPaths {P N : Type} [Group P] [Group N]
    {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode} (B : GroupSplitting h S R) :
    restrictToAtlas s (functionDiagram B SurfaceContexts.pathGroupoids (NowhereZero.none _)) ⟶
      functionDiagram B (pathGroupoids s) (NowhereZero.none _) :=
  restrictActionDiagram (atlasInclusion s) (functionSystem S) B SurfaceContexts.pathGroupoids
    (functionSystem_monoidal _) ((NowhereZero.none _).allowedScaling _)

abbrev jetCospan : ComparisonCospan (jetPaths s) (jetSlots A) where
  apex := functionDiagram jetGroupSplitting (discreteSlots (AtlasContexts A)) (NowhereZero.none _)
  left := restrictPaths s jetGroupSplitting ≫ mapDiagram jetGroupSplitting (NowhereZero.none _) (forgetPaths s)
  right := toFunctionDiagram jetGroupSplitting (discreteSlots (AtlasContexts A)) (NowhereZero.none _)
  right_we := toFunctionDiagram_weakEquiv jetGroupSplitting (slotIndices (AtlasContexts A)) (NowhereZero.none _)

abbrev frameCospan (h : PhaseMode) : ComparisonCospan (framePaths s h) (frameSlots A h) where
  apex := frameDiagram h (discreteSlots (AtlasContexts A)) (NowhereZero.none _)
  left := restrictPaths s (frameGroupSplitting h) ≫ mapDiagram (frameGroupSplitting h) (NowhereZero.none _) (forgetPaths s)
  right := toFrameDiagram h (discreteSlots (AtlasContexts A)) (NowhereZero.none _)
  right_we := toFrameDiagram_weakEquiv h (slotIndices (AtlasContexts A)) (NowhereZero.none _)

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.Cylinder
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 60000

namespace AtlasContexts

abbrev pointContext (A : Atlas) (g : Bool) (i : A.Label) : AtlasContexts A g :=
  one Topology.Prism.unit i

variable {A : Atlas} {g : Bool} (i j : A.Label)
  (f : FiberEmbedding (A.productChart i).surface (A.productChart j).surface)

def unaryMorphism (p : g = false → f.flip = false) :
    PlacementMorphism (pointContext A g i) (pointContext A g j) where
  path := 𝟙 _
  send n := n
  embeddingFamily _ := .constFamily _ f
  ok _ := p
  disjointImages ne _ _ := (ne (Subsingleton.elim ..)).elim

abbrev placement (p : g = false → f.flip = false) :=
  (unaryMorphism i j f p).move

lemma active_placement (p : g = false → f.flip = false) :
    Active (placement i j f p) := (unaryMorphism i j f p).active

abbrev unaryPlacement (r : DirectEmbedding (A.productChart i) (A.productChart j)) :
    singleContext A i ⟶ singleContext A j :=
  placement i j r.toFiberEmbedding fun _ => r.direct

lemma active_unaryPlacement (r : DirectEmbedding (A.productChart i) (A.productChart j)) :
    Active (unaryPlacement i j r) :=
  active_placement _ _ _ _

lemma unaryPlacement_id : unaryPlacement i i (.refl _) = 𝟙 _ := by
  symm
  exact PlacementMorphism.ext_move rfl (fun _ => rfl) (fun _ => rfl)

end AtlasContexts

def pairAtlas (F G : ProductChart) : Atlas := ⟨Bool, fun b => cond b G F⟩

lemma pairAtlas_decomposable {F G : ProductChart} (s : F.Decomposable) (t : G.Decomposable) :
    (pairAtlas F G).Decomposable
  | false => s
  | true => t

namespace SurfaceContexts
variable {F G : ProductChart} (s : F.Decomposable) (t : G.Decomposable)

abbrev singleContext : SurfaceContexts := ⟨Opposite.op Topology.Prism.unit, 1, fun _ => ⟨F, s⟩⟩

abbrev placement (f : FiberEmbedding F.surface G.surface) : singleContext s ⟶ singleContext t :=
  (includeContexts (pairAtlas_decomposable s t) true).map (AtlasContexts.placement
      (A := pairAtlas F G) false true f (by simp))

lemma active_placement (f : FiberEmbedding F.surface G.surface) : Active (placement s t f) :=
  (up_preservesCuts (pairAtlas_decomposable s t) true).active (AtlasContexts.active_placement
      (A := pairAtlas F G) false true f (by simp))

variable {A : Atlas} (a : A.Decomposable) (g : Bool) (i j : A.Label)

lemma up_reflectionArrow (n : Reflections A) :
    (includeContexts a true).map (reflectionArrow n (AtlasContexts.singleContext A i)) =
      placement (a i) (a i) (n i).reflection := rfl

abbrev pathFiber := SurfaceContexts.pathGroupoids.presentedGroupoid (singleContext s)

abbrev placementPaths (f : FiberEmbedding F.surface G.surface) :
    (pathFiber s).V ⥤ (pathFiber t).V :=
  SurfaceContexts.pathGroupoids.forwardMap (active_placement s t f)

abbrev includePath (i : Fin 1) : SurfacePathGroupoid Topology.Prism.unit F ⥤ (pathFiber s).V :=
  SumGroupoid.slot (fun _ => SurfacePathGroupoid Topology.Prism.unit F) i

abbrev constantPaths : F.Paths ⥤ (pathFiber s).V :=
  MappingGroupoid.constantFunctor _ _ ⋙ includePath s 0

def path : (pathFiber s).V ⥤ F.Paths :=
  CategoryTheory.Sigma.desc (fun _ : Fin 1 => MappingGroupoid.evaluation F.surface.X
      Topology.Prism.unit.point)

lemma constantPaths_path : constantPaths s ⋙ path s = 𝟭 _ :=
  MappingGroupoid.constantFunctor_evaluation _ _

lemma path_constantPaths : path s ⋙ constantPaths s = 𝟭 _ := by
  refine SumGroupoid.ext (X := fun _ : Fin 1 => SurfacePathGroupoid Topology.Prism.unit F)
    (fun i => ?_)
  cases Subsingleton.elim (0 : Fin 1) i
  change MappingGroupoid.evaluation F.surface.X Topology.Prism.unit.point ⋙
    (MappingGroupoid.constantFunctor _ _ ⋙ includePath s 0) =
    includePath s 0
  rw [← Functor.assoc, MappingGroupoid.point_evaluation]
  rfl

set_option maxHeartbeats 250000 in
lemma constantPaths_placementPaths (f : FiberEmbedding F.surface G.surface) :
    constantPaths s ⋙ placementPaths s t f = FundamentalGroupoid.map ⟨_, f.cont⟩ ⋙ constantPaths
      t :=
  AtlasContexts.includeConstant_along_hold (pairAtlas_decomposable s t)
    (AtlasContexts.active_placement (g := true) (A := pairAtlas F G) false true f (by simp))
      (i := (0 : Fin 1)) (j := (0 : Fin 1)) rfl f rfl

lemma placementPaths_path (f : FiberEmbedding F.surface G.surface) :
    placementPaths s t f ⋙ path t = path s ⋙ FundamentalGroupoid.map ⟨_, f.cont⟩ := by
  rw [← Functor.id_comp (placementPaths s t f), ← path_constantPaths, Functor.assoc (path s)
      (constantPaths s), constantPaths_placementPaths,
    Functor.assoc, Functor.assoc, constantPaths_path]
  rfl

end SurfaceContexts

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.DGCat

open AtlasContexts

namespace AtlasContexts
variable {A : Atlas}
variable {x y : AtlasContexts A}

lemma by_day {f : withReflections x ⟶ withReflections y} (hf : Active f)
    (m : ∀ i, Reflection (x.productChart i)) :
    ∃ (p : withReflections x ⟶ withReflections x) (q : x ⟶ y),
      Active p ∧ Active q ∧ p ≫ (allowReflectionFunctor A).map q = f := by
  choose j r using (active_iff _).mp hf
  let s : PlacementMorphism (withReflections x) (withReflections x) := {
    path := 𝟙 _
    send := fun i => i
    embeddingFamily := fun i => if (embeddingFamily f (r i)).flip then (m i).embeddingFamily _ else EmbeddingFamily.refl _ _
    disjointImages := fun h u v => (h (u.trans v.symm)).elim
    ok := by rintro _ ⟨⟩
  }
  let g := s.move ≫ f
  have sunlight : ∀ k i, ∀ h : hits g i k, (embeddingFamily g h).flip = false := by
    intro k i h
    have e : hits g i (j i) := ⟨_, r i, rfl⟩
    cases clear_of_atlasMap g e h
    rw [embeddingFamily_comp (show hits s.move i i from rfl) (r i)]
    change ((s.embeddingFamily i).flip ^^ _) = _
    dsimp only [s]
    cases (embeddingFamily f (r i)).flip
    · rfl
    · exact congrArg (· ^^ true) (m i).flip

  have p : s.move ≫ s.move = 𝟙 _ := by
    rw [s.move_seq]
    symm
    refine PlacementMorphism.ext_move rfl (fun _ => rfl) (fun i => ?_)
    change EmbeddingFamily.refl _ _ = ((s.embeddingFamily i).pull (𝟙 _)).comp (s.embeddingFamily i)
    dsimp only [s]
    split
    · exact ((m i).squared _).symm
    · exact (EmbeddingFamily.compose_refl _).symm
  let q : x ⟶ y :=
    morphism (path (x := withReflections x) (y := withReflections y) g) (fun k => {
      support := (disjointFamily g k).support
      atVar := (disjointFamily g k).atVar
      disjointImages := (disjointFamily g k).disjointImages
      ok := fun i h _ => sunlight k i h
    }) (clear_of_atlasMap g)
  refine ⟨_, q, s.active, (active_iff q).mpr
    ((active_iff g).mp (s.active.comp hf)), ?_⟩
  change _ ≫ s.move ≫ f = f
  rw [← assoc, p, id_comp]

end AtlasContexts

namespace SurfaceContexts

variable {A : Atlas} (s : A.Decomposable) {x y : AtlasContexts A}

lemma by_day {f : (includeContexts s false).obj x ⟶ (includeContexts s false).obj y}
    (hf : Active f) (m : ∀ i, Reflection (x.productChart i)) :
    ∃ (p : (includeContexts s false).obj x ⟶ (includeContexts s false).obj x) (q : x ⟶ y),
      Active p ∧ Active q ∧ p ≫ (includeContexts s false).map q = f := by
  let t : withReflections x ⟶ withReflections y :=
    ⟨f.base, f.fiber.term, f.fiber.apart⟩
  have ht : Active t :=
    (active_iff _).mpr ((TermContext.active_iff f.fiber).mp hf)
  obtain ⟨p, q, hp, hq, e⟩ := AtlasContexts.by_day ht m
  refine ⟨(includeContexts s true).map p, q, (up_preservesCuts s true).active hp, hq, ?_⟩
  change _ ≫ (includeContexts s true).map ((allowReflectionFunctor A).map q) = _
  rw [← map_comp, e]
  rfl

end SurfaceContexts

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG _root_.CategoryTheory Category Skein.EnhancedSewing
set_option backward.isDefEq.respectTransparency false
attribute [local instance] DGCat.relativeDK

class IntegratesModels : Prop where
  wide_framePaths {A : Atlas} (s : A.Decomposable) (h : PhaseMode) :
    ExtendedFromDisk A (framePaths s.withDisk h).activeCat
  wide_jetPaths {A : Atlas} (s : A.Decomposable) :
    ExtendedFromDisk A (jetPaths s.withDisk).activeCat

end Holonomy

end

end OAI.Geometry.ExoticSphere

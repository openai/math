import OAI.Geometry.ExoticSphere.Holonomy.SurfacePathModels

/-!
Compatible restrictions over atlases induce natural maps of vacuum endomorphisms at each surface.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram
variable {C : Type*} [Category* C] [Relative C] [MonoidalCategory C] [SymmetricCategory C]
  {A : Atlas}

namespace RestrictionIso
variable {k : A.Key} {X₀ Y₀ : SplitDiagram (AtlasContexts diskAtlas) C}
  {X Y : SplitDiagram (AtlasContexts A.withDisk) C}
  {r : RestrictionIso (includeDisk A k) X₀ X} {s : RestrictionIso (includeDisk A k) Y₀ Y}
  [PointwiseConservative C] [ExtendsLeft C] [Finality C] [Saturated C] [AdmitsExtension C]
  {f : DerivedHom X₀ Y₀} {g : DerivedHom X Y}

lemma Commutes.reflectionEquivariant {n : Reflections A} (h : r.Commutes s f g)
    (wx : ExtendedFromDisk A X.activeCat)
    (hy : (contextEnvironment A.withDisk).IsLocal Y.activeCat)
    {x₀ : DerivedReflection diskReflections X₀} {y₀ : DerivedReflection diskReflections Y₀}
    {x : DerivedReflection n.withDisk X} {y : DerivedReflection n.withDisk Y}
    (hx : ReflectionEquivariant (restrictAction k x) x₀ r.arrow)
    (hy' : ReflectionEquivariant (restrictAction k y) y₀ s.arrow)
    (hf : ReflectionEquivariant x₀ y₀ f) :
    ReflectionEquivariant x y g := by
  apply (reflectionEquivariant_iff k wx hy x y g).mpr
  have e : (includeDisk A k).derivedPull g = r.arrow ≫ f ≫ CategoryTheory.inv s.arrow := by
    rw [← assoc, ← show _ = _ from h, assoc, IsIso.hom_inv_id, comp_id]
  rw [e]
  exact ReflectionEquivariant.comp _ _ _ hx (ReflectionEquivariant.comp _ _ _ hf
      (ReflectionEquivariant.inv _ _ hy'))

lemma Commutes.side {J : Type} [SmallCategory J] [HasProjections J]
    {v : AtlasContexts A.withDisk ⥤ J} {q : PreservesCuts v}
    {U V : SplitDiagram J C} {a : RestrictionIso q X U} {b : RestrictionIso q Y V}
      {k' : DerivedHom U V}
    (h : r.Commutes s f g) (e : (r.comp a).Commutes (s.comp b) f k')
    (wx : ExtendedFromDisk A X.activeCat) (hy : (contextEnvironment A.withDisk).IsLocal
        Y.activeCat) :
    a.Commutes b g k' := by
  let p := includeDisk A k
  rw [Commutes, ← cancel_epi (CategoryTheory.inv a.arrow)]
  apply (bijective_transport_map k wx hy).1
  rw [HoAction.comp, HoAction.comp _ (CategoryTheory.inv a.arrow), HoAction.comp, HoAction.comp,
    ← cancel_mono s.arrow, assoc, assoc, assoc, assoc,
    show p.derivedPull g ≫ _ = _ from h, ← p.comp_derivedPull]
  simp only [Commutes, RestrictionIso.comp] at e
  erw [e, assoc]

end RestrictionIso

variable (s : A.Decomposable) (k : A.Key) {I : Type} (r : I → A.Label)

include s in
theorem decomposable_pull : (A.pull r).Decomposable := fun _ => s _

def includeDiskEndInclusion (X : SplitDiagram SurfaceContexts C) :
    (includeDisk A k).pullObj (restrictToAtlas s.withDisk X) ⟶ restrictToAtlas diskAtlas_decomposable X :=
  𝟙 _

def restrictAtlasEndInclusion (X : SplitDiagram SurfaceContexts C) :
    (restrictAtlas A r).pullObj (restrictToAtlas s.withDisk X) ⟶ restrictToAtlas
      (decomposable_pull s r).withDisk X :=
  𝟙 _

def restrictToAtlasIncludeDisk (X : SplitDiagram SurfaceContexts C) :
    RestrictionIso (includeDisk A k) (restrictToAtlas diskAtlas_decomposable X)
      (restrictToAtlas s.withDisk X) where
  arrow := ho (includeDiskEndInclusion s k X)
  iso := (WeakEq.id (restrictToAtlas diskAtlas_decomposable X)).isIso

def restrictionChange (X : SplitDiagram SurfaceContexts C) :
    RestrictionIso (restrictAtlas A r) (restrictToAtlas (decomposable_pull s r).withDisk X)
      (restrictToAtlas s.withDisk X) where
  arrow := ho (restrictAtlasEndInclusion s r X)
  iso := (WeakEq.id (restrictToAtlas (decomposable_pull s r).withDisk X)).isIso

lemma RestrictionIso.eq {I J : Type} [SmallCategory I] [SmallCategory J]
    [HasProjections I] [HasProjections J] {X : SplitDiagram I C} {Y : SplitDiagram J C}
    {u : I ⥤ J} {p : PreservesCuts u} {a b : RestrictionIso p X Y}
    (h : a.arrow = b.arrow) : a = b := by
  cases a; cases b; cases h; rfl

lemma restrictToAtlas_next (l : (A.pull r).Key) (X : SplitDiagram SurfaceContexts C) :
    (restrictToAtlasIncludeDisk (decomposable_pull s r) l X).comp (restrictionChange s r X) =
      restrictToAtlasIncludeDisk s (r ∘ l) X := by
  apply RestrictionIso.eq
  let p := includeDisk (A.pull r) l
  change p.derivedPull (ho (𝟙 (restrictToAtlas (decomposable_pull s r).withDisk X))) ≫
      ho (𝟙 (restrictToAtlas diskAtlas_decomposable X)) =
    ho (𝟙 (restrictToAtlas diskAtlas_decomposable X))
  erw [ho_id, HoAction.id, id_comp]

variable {X Y : SplitDiagram SurfaceContexts C}

lemma restrictToAtlas_side [PointwiseConservative C] [ExtendsLeft C] [Finality C] [Saturated C]
    [AdmitsExtension C]
    {s : A.Decomposable} {k : A.Key} {r : I → A.Label} {l : (A.pull r).Key}
    {f : DerivedHom (restrictToAtlas diskAtlas_decomposable X) (restrictToAtlas diskAtlas_decomposable Y)}
    {g : DerivedHom (restrictToAtlas (decomposable_pull s r).withDisk X)
        (restrictToAtlas (decomposable_pull s r).withDisk Y)}
    {h : DerivedHom (restrictToAtlas s.withDisk X) (restrictToAtlas s.withDisk Y)}
    (left : (restrictToAtlasIncludeDisk (decomposable_pull s r) l X).Commutes
        (restrictToAtlasIncludeDisk (decomposable_pull s r) l Y) f g)
    (right : (restrictToAtlasIncludeDisk s k X).Commutes (restrictToAtlasIncludeDisk s k Y) f h)
    (wx : ExtendedFromDisk (A.pull r) (restrictToAtlas (decomposable_pull s r).withDisk
          X).activeCat)
    (hy : (contextEnvironment (A.pull r).withDisk).IsLocal (restrictToAtlas
          (decomposable_pull s r).withDisk Y).activeCat) :
    (restrictionChange s r X).Commutes (restrictionChange s r Y) g h := by
  refine left.side ?_ wx hy
  cases A.key_eq (r ∘ l) k
  rw [restrictToAtlas_next, restrictToAtlas_next]
  exact right

lemma restrictToAtlasIncludeDisk_shaft (X : SplitDiagram SurfaceContexts C) :
    (restrictToAtlasIncludeDisk s k X).arrow = ho (includeDiskEndInclusion s k X) := rfl

lemma restrictToAtlasIncludeDisk_join (f : X ⟶ Y) :
    (restrictToAtlasIncludeDisk s k X).Commutes (restrictToAtlasIncludeDisk s k Y)
      (ho ((atlasRestriction diskAtlas_decomposable).map f))
        (ho ((atlasRestriction s.withDisk).map f)) := by
  rw [RestrictionIso.Commutes, PreservesCuts.derivedPull_ho, restrictToAtlasIncludeDisk_shaft,
      restrictToAtlasIncludeDisk_shaft]
  let g := (atlasRestriction diskAtlas_decomposable).map f
  change ho g ≫ ho (𝟙 _) = ho (𝟙 _) ≫ ho g
  rw [ho_id, ho_id, id_comp, comp_id]

lemma restrictionChange_shaft (X : SplitDiagram SurfaceContexts C) :
    (restrictionChange s r X).arrow = ho (restrictAtlasEndInclusion s r X) := rfl

lemma restrictionChange_join (f : X ⟶ Y) :
    (restrictionChange s r X).Commutes (restrictionChange s r Y)
      (ho ((atlasRestriction (decomposable_pull s r).withDisk).map f))
        (ho ((atlasRestriction s.withDisk).map f)) := by
  rw [RestrictionIso.Commutes, PreservesCuts.derivedPull_ho, restrictionChange_shaft,
      restrictionChange_shaft]
  let g := (atlasRestriction (decomposable_pull s r).withDisk).map f
  change ho g ≫ ho (𝟙 _) = ho (𝟙 _) ≫ ho g
  rw [ho_id, ho_id, id_comp, comp_id]

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram
attribute [local instance] DGCat.relativeDK

set_option maxRecDepth 4000
set_option maxHeartbeats 70000

structure AtlasComparison (X Y : SplitDiagram SurfaceContexts DGCat) where
  map {A : Atlas} (s : A.Decomposable) : DerivedHom (restrictToAtlas s.withDisk X) (restrictToAtlas s.withDisk Y)
  side {A : Atlas} (s : A.Decomposable) {I : Type} (r : I → A.Label) :
    (restrictionChange s r X).Commutes (restrictionChange s r Y) (map (decomposable_pull s r)) (map s)

namespace AtlasComparison
variable {X Y Z : SplitDiagram SurfaceContexts DGCat}
  (q : AtlasComparison X Y) (x : Pointing X) (y : Pointing Y) (z : Pointing Z)
  {A : Atlas} (s : A.Decomposable) {I : Type} (r : I → A.Label)

def strict (f : X ⟶ Y) : AtlasComparison X Y where
  map s := ho ((atlasRestriction s.withDisk).map f)
  side _ _ _ := restrictionChange_join ..

def comp (u : AtlasComparison Y Z) : AtlasComparison X Z where
  map s := q.map s ≫ u.map s
  side s _ _ := (q.side s _).comp (u.side s _)

abbrev diskObject (i : A.withDisk.Label) := AtlasContexts.singleContext A.withDisk i

/-- At a sphere. -/
def comparisonAt (i : A.withDisk.Label) :
    DerivedHom (x.endAlgebra.obj (SurfaceContexts.singleContext (s.withDisk i)))
      (y.endAlgebra.obj (SurfaceContexts.singleContext (s.withDisk i))) :=
  derivedEval (diskObject i)
    ((x.pull (atlasInclusion s.withDisk)).derivedEnd (y.pull (atlasInclusion s.withDisk)) (q.map s))

lemma charge_natural (i j : A.withDisk.Label)
    (f : DirectEmbedding (A.withDisk.productChart i) (A.withDisk.productChart j)) :
    q.comparisonAt x y s i ≫ ho (y.endAlgebra.map
      (SurfaceContexts.active_placement (s.withDisk i) (s.withDisk j) f.toFiberEmbedding)) =
    ho (x.endAlgebra.map (SurfaceContexts.active_placement _ _ f.toFiberEmbedding)) ≫
      q.comparisonAt x y s j :=
  derivedEval_natural (AtlasContexts.active_unaryPlacement i j f)
    ((x.pull (atlasInclusion s.withDisk)).derivedEnd (y.pull (atlasInclusion s.withDisk)) (q.map s))

lemma restrictAtlas_tip_crown (j : AtlasContexts (A.pull r).withDisk) :
    ((restrictionChange s r X).endomorphisms
        (x.pull (atlasInclusion (decomposable_pull s r).withDisk))
      (x.pull (atlasInclusion s.withDisk))).app j = 𝟙 _ := by
  rw [RestrictionIso.app_endomorphisms, restrictionChange_shaft]
  let x' := x.pull (atlasInclusion (decomposable_pull s r).withDisk)
  change derivedEval j (x'.derivedEnd x' (ho (𝟙 _))) = _
  rw [ho_id, Pointing.derivedEnd_id]
  exact HoAction.id ..

lemma charge_map (i : OptionalIndex I) :
    q.comparisonAt x y s (OptionalIndex.map r i) =
     q.comparisonAt x y (decomposable_pull s r) i := by
  have h := ((q.side s r).whiskerLabels
    (x.pull (atlasInclusion (decomposable_pull s r).withDisk)) (x.pull (atlasInclusion s.withDisk))
    (y.pull (atlasInclusion (decomposable_pull s r).withDisk)) (y.pull (atlasInclusion s.withDisk))).app (diskObject i)
  rw [restrictAtlas_tip_crown, restrictAtlas_tip_crown, comp_id, id_comp] at h
  exact h

theorem singletonAtlas_decomposable {F : ProductChart} (h : F.Decomposable) :
    (singletonAtlas F).Decomposable := fun _ => h

variable {F G : ProductChart}

def diskComparison (t : F.Decomposable) :
    DerivedHom (x.endAlgebra.obj (SurfaceContexts.singleContext t))
      (y.endAlgebra.obj (SurfaceContexts.singleContext t)) :=
  q.comparisonAt x y (singletonAtlas_decomposable t) ((singletonAtlas F).send ())

lemma charge_send (l : A.Label) :
    q.comparisonAt x y s (A.send l) = q.diskComparison x y (s l) :=
  q.charge_map x y s (fun _ : Unit => l) ((singletonAtlas (A.productChart l)).send ())

private lemma chargeLabel_refl (t : F.Decomposable) :
    ho (x.endAlgebra.map (SurfaceContexts.active_placement t t
          (DirectEmbedding.refl F).toFiberEmbedding)) = 𝟙 _ := by
  have e : SurfaceContexts.placement t t (DirectEmbedding.refl F).toFiberEmbedding = 𝟙 _ := by
    change (includeContexts (singletonAtlas_decomposable t) false).map (AtlasContexts.unaryPlacement () ()
        (DirectEmbedding.refl F)) = _
    rw [AtlasContexts.unaryPlacement_id]
    exact CategoryTheory.Functor.map_id ..
  simp only [e, SplitDiagram.map_id, ho_id]

lemma comparisonAt_eq_diskComparison (i : A.withDisk.Label) :
    q.comparisonAt x y s i = q.diskComparison x y (s.withDisk i) := by
  let j := OptionalIndex.map A.send i
  have e :=
    q.charge_natural x y s.withDisk j (A.withDisk.send i) (DirectEmbedding.refl
        (A.withDisk.productChart i))
  rw [chargeLabel_refl, chargeLabel_refl, comp_id, id_comp] at e
  exact (q.charge_map x y s.withDisk A.send i).symm.trans (e.trans (q.charge_send x y s.withDisk i))

lemma natural (t : F.Decomposable) (v : G.Decomposable) (f : DirectEmbedding F G) :
    q.diskComparison x y t ≫ ho (y.endAlgebra.map (SurfaceContexts.active_placement t v
          f.toFiberEmbedding)) =
      ho (x.endAlgebra.map (SurfaceContexts.active_placement t v f.toFiberEmbedding)) ≫
        q.diskComparison x y v := by
  have e := q.charge_natural x y (pairAtlas_decomposable t v)
    ((pairAtlas F G).send false) ((pairAtlas F G).send true) f
  rw [charge_send, charge_send] at e
  exact e

section Mirror
variable {A : Atlas} (n : Reflections A)
  {U V : SplitDiagram (AtlasContexts A) DGCat} (u : Pointing U) (v : Pointing V)

def changeComparison (p : DerivedReflection n U) (i : AtlasContexts A) :
    DerivedHom (u.endAlgebra.obj i) (u.endAlgebra.obj i) :=
  (derivedEval i (u.derivedEnd (u.pull (reflectionFunctor_preservesCuts n)) p) :)

lemma swirl_ho (p : U ⟶ (reflectionFunctor_preservesCuts n).pullObj U) (i : AtlasContexts A) :
    changeComparison n u (ho p) i =
      ho ((u.endAlgebraMap (u.pull (reflectionFunctor_preservesCuts n)) p).app i) := by
  rw [changeComparison, Pointing.derivedEnd_ho]
  exact derivedEval_ho ..

lemma swirl_reflectionEquivariant {p : DerivedReflection n U} {r : DerivedReflection n V}
    {f : DerivedHom U V}
    (h : ReflectionEquivariant p r f) (i : AtlasContexts A) :
    derivedEval i (u.derivedEnd v f) ≫ changeComparison n v r i =
     changeComparison n u p i ≫ derivedEval i (u.derivedEnd v f) := by
  have e := congrArg (fun g => derivedEval i (u.derivedEnd (v.pull (reflectionFunctor_preservesCuts n)) g)) h
  rw [Pointing.derivedEnd_comp u v, Pointing.derivedEnd_comp u (u.pull (reflectionFunctor_preservesCuts n)),
    HoAction.comp, HoAction.comp, Pointing.derivedEval_derivedEnd_pull] at e
  exact e

end Mirror

lemma reflection (n : Reflections A.withDisk) {p : DerivedReflection n
      (restrictToAtlas s.withDisk X)}
    {r : DerivedReflection n (restrictToAtlas s.withDisk Y)} (h : ReflectionEquivariant p r
        (q.map s)) (i : A.withDisk.Label) :
    q.diskComparison x y (s.withDisk i) ≫ changeComparison n (y.pull (atlasInclusion s.withDisk)) r
      (diskObject i) =
      changeComparison n (x.pull (atlasInclusion s.withDisk)) p (diskObject i) ≫
        q.diskComparison x y (s.withDisk i) := by
  rw [← comparisonAt_eq_diskComparison]
  exact swirl_reflectionEquivariant _ _ _ h _

lemma charge_comp (u : AtlasComparison Y Z) (i : A.withDisk.Label) :
    (q.comp u).comparisonAt x z s i = q.comparisonAt x y s i ≫ u.comparisonAt y z s i := by
  unfold comparisonAt
  change derivedEval _ (Pointing.derivedEnd _ _ (_ ≫ _)) = _
  rw [Pointing.derivedEnd_comp _ (y.pull (atlasInclusion s.withDisk))]
  exact HoAction.comp ..

variable [HasInitialNullary SurfaceContexts]

lemma charge_strict (f : X ⟶ Y) (i : A.withDisk.Label) :
    (strict f).comparisonAt x y s i =
      ho ((x.endAlgebraMap y f).app (SurfaceContexts.singleContext (s.withDisk i))) := by
  unfold comparisonAt
  change derivedEval _ (Pointing.derivedEnd _ _ (ho _)) = _
  rw [Pointing.derivedEnd_ho]
  exact derivedEval_ho ..

end AtlasComparison
end Holonomy

end

end OAI.Geometry.ExoticSphere

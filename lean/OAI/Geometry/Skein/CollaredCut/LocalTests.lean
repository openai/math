import OAI.CategoryTheory.DG.NerveCocone
import OAI.Geometry.Skein.CollaredCut.LabeledCuts
import OAI.Topology.PrismDescent.Deformations

/-!
Local tests on finite sets of levels define a category of admissible lifts. Its asphericity allows
the test data to be forgotten.
-/

/-! ## Resolution by levels -/

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing
open OAI.Topology.PrismDescent OAI.CategoryTheory.DG
open _root_.CategoryTheory Opposite Set

/-- Prismatic arrows are continuous. -/
lemma prism_continuous {P Q : Topology.Prism} (r : P ⟶ Q) : Continuous (fun p => (r p : Q)) := by
  obtain ⟨g, h, e⟩ := Topology.Prism.piecewiseLinear r
  have t : (Topology.AffinePlot.top _).Piecewise g P.s :=
    h.by_piece fun _ ht _ => by
      rintro ⟨a, ha⟩
      exact .one ht (a.continuous_of_finiteDimensional.continuousOn.congr ha)
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
    ((congrArg Continuous (funext e)).mp t.continuousOn.domRestrict)

abbrev ParamIndex (I : Type) := I × Topology.Prismᵒᵖ

abbrev paramProj (I : Type) [SmallCategory I] : ParamIndex I ⥤ Topology.Prismᵒᵖ :=
  CategoryTheory.Prod.snd ..

variable {X : Plots} {P Q : Topology.Prism} {I : Type} [SmallCategory I]

/-- Any indexing of finite nonempty subsets of U, arrows given by dropping. -/
structure FiniteLevelSets (U : Set Band) (I : Type) [SmallCategory I] where
  set : I → Set Band
  sub (i) : set i ⊆ U
  fin (i) : (set i).Finite
  ne (i) : (set i).Nonempty
  all (S : Set Band) : S ⊆ U → S.Finite → S.Nonempty → ∃ i, set i = S
  map {i j} : (i ⟶ j) → set j ⊆ set i
  drop {i j} : set j ⊆ set i → (i ⟶ j)

def CutScale.finiteLevelSets : FiniteLevelSets univ CutScale where
  set s := range s.height
  sub _ := subset_univ _
  fin _ := finite_range _
  ne _ := range_nonempty _
  all S _ := CutScale.exists_range_eq S
  map := CutScale.Hom.subset
  drop := ofSubset

structure ScalesIn (U : Set Band) where
  cutScale : CutScale
  mem (i) : cutScale.height i ∈ U

instance (U : Set Band) : SmallCategory (ScalesIn U) where
  Hom s t := s.cutScale ⟶ t.cutScale
  id s := 𝟙 s.cutScale
  comp f g := f ≫ g
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

instance (U : Set Band) : Quiver.IsThin (ScalesIn U) :=
  fun s t => inferInstanceAs (Subsingleton (s.cutScale ⟶ t.cutScale))

def ScalesIn.incl (U : Set Band) : ScalesIn U ⥤ CutScale where
  obj := ScalesIn.cutScale
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def ScalesIn.finiteLevelSets (U : Set Band) : FiniteLevelSets U (ScalesIn U) where
  set s := range s.cutScale.height
  sub s := range_subset_iff.mpr s.mem
  fin _ := finite_range _
  ne _ := range_nonempty _
  all S hs hf hn := by
    obtain ⟨s, rfl⟩ := CutScale.exists_range_eq S hf hn
    exact ⟨⟨s, range_subset_iff.mp hs⟩, rfl⟩
  map := CutScale.Hom.subset
  drop := CutScale.ofSubset

variable {U : Set Band}

namespace FiniteLevelSets

def copy (B : FiniteLevelSets U I) (i j : I) : I :=
  (B.all _ (union_subset (B.sub i) (B.sub j)) ((B.fin i).union (B.fin j))
    ((B.ne i).mono subset_union_left)).choose

lemma copy_set (B : FiniteLevelSets U I) (i j) : B.set (B.copy i j) = B.set i ∪ B.set j :=
  (B.all _ (union_subset (B.sub i) (B.sub j)) ((B.fin i).union (B.fin j))
    ((B.ne i).mono subset_union_left)).choose_spec

end FiniteLevelSets

structure LevelTest (X : Plots) where
  ok (t : Band) {P : Topology.Prism} (x : X.obj (op P)) : Prop
  map {P Q : Topology.Prism} (r : Q ⟶ P) {t} {x} : ok t x → ok t (X.map r.op x)

namespace LevelTest

variable (A : LevelTest X)

def PassesAll (S : Set Band) {P : Topology.Prism} (x : X.obj (op P)) :=
  ∀ t ∈ S, A.ok t x

def testedPlots (S : Set Band) : Plots where
  obj P := {x : X.obj P // A.PassesAll S x}
  map r := ↾fun x => ⟨X.map r x.val, fun _ h => A.map r.unop (x.prop _ h)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (X.map_id_apply _ _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (X.map_comp_apply ..)

def testDiagram (B : FiniteLevelSets U I) : ParamIndex I ⥤ Type where
  obj z := {x : X.obj z.2 // A.PassesAll (B.set z.1) x}
  map f := ↾fun x => ⟨X.map f.2 x.val, fun _ h => A.map f.2.unop (x.prop _ (B.map f.1 h))⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (X.map_id_apply _ _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (X.map_comp_apply ..)

def aug (B : FiniteLevelSets U I) : A.testDiagram B ⟶ paramProj I ⋙ X where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

def HasPassingLevel (U : Set Band) (x : X.obj (op P)) := ∃ t ∈ U, A.ok t x

variable {A}

lemma HasPassingLevel.map {x : X.obj (op P)} (h : A.HasPassingLevel U x) (r : Q ⟶ P) :
    A.HasPassingLevel U (X.map r.op x) :=
  let ⟨_, ht, k⟩ := h
  ⟨_, ht, A.map r k⟩

lemma HasPassingLevel.iff (B : FiniteLevelSets U I) (x : X.obj (op P)) :
    A.HasPassingLevel U x ↔ ∃ i, A.PassesAll (B.set i) x := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨i, hi⟩ := B.all {t} (singleton_subset_iff.mpr ht)
      (finite_singleton _) (singleton_nonempty _)
    exact ⟨i, by rw [hi]; rintro _ rfl; exact h⟩
  · rintro ⟨i, h⟩
    obtain ⟨t, ht⟩ := B.ne i
    exact ⟨_, B.sub i ht, h t ht⟩

variable (A)

def LocallyPasses (U : Set Band) (x : X.obj (op P)) :=
  ∀ p : P, ∃ V : Set P, IsOpen V ∧ p ∈ V ∧
    ∀ (Q : Topology.Prism) (r : Q ⟶ P), range r ⊆ V →
      A.HasPassingLevel U (X.map r.op x)

variable {A}

lemma HasPassingLevel.locallyPasses {x : X.obj (op P)} (h : A.HasPassingLevel U x) :
    A.LocallyPasses U x :=
  fun _ => ⟨univ, isOpen_univ, trivial, fun _ r _ => h.map r⟩

lemma LocallyPasses.map {x : X.obj (op P)} (h : A.LocallyPasses U x) (r : Q ⟶ P) :
    A.LocallyPasses U (X.map r.op x) := by
  intro q
  obtain ⟨_, hV, hp, h⟩ := h (r q)
  refine ⟨_, hV.preimage (prism_continuous r), hp, ?_⟩
  intro R s hs
  rw [← X.map_comp_apply]
  exact h _ (s ≫ r) (range_subset_iff.mpr (fun _ => hs (mem_range_self _)))

variable (A)

def locallyPassingPlots (U : Set Band) : Plots where
  obj P := {x : X.obj P // A.LocallyPasses U x}
  map r := ↾fun x => ⟨X.map r x.val, x.prop.map _⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (X.map_id_apply _ _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (X.map_comp_apply ..)

def paramProjIn (U : Set Band) : A.locallyPassingPlots U ⟶ X where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

lemma hit_locallyPasses {x : X.obj (op P)} :
    InImage (A.paramProjIn U) P x ↔ A.LocallyPasses U x :=
  ⟨by rintro ⟨x, rfl⟩; exact x.prop, fun h => ⟨⟨_, h⟩, rfl⟩⟩

def passesSome (U : Set Band) : Plots where
  obj P := {x : X.obj P // A.HasPassingLevel U x}
  map r := ↾fun x => ⟨X.map r x.val, x.prop.map _⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (X.map_id_apply _ _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (X.map_comp_apply ..)

def forgetTestsIn (U : Set Band) : A.passesSome U ⟶ A.locallyPassingPlots U where
  app _ := ↾fun x => ⟨x.val, x.prop.locallyPasses⟩
  naturality _ _ _ := rfl

def forgetTests (B : FiniteLevelSets U I) : A.testDiagram B ⟶ paramProj I ⋙ A.passesSome U where
  app _ := ↾fun x => ⟨x.val, (HasPassingLevel.iff B _).mpr ⟨_, x.prop⟩⟩
  naturality _ _ _ := rfl

lemma forgetTestsIn_ps [Descent] : Resolves (A.forgetTestsIn U) := by
  refine Descent.subdivision _ (fun _ _ _ e => by
    have q := congrArg Subtype.val e
    exact Subtype.ext q) ?_
  intro P y p
  obtain ⟨_, hV, hp, h⟩ := y.prop p
  exact ⟨_, hV, hp, fun _ r hr => ⟨⟨_, h _ r hr⟩, rfl⟩⟩

variable {A} {B : FiniteLevelSets U I} {x : (A.passesSome U).Elements}

abbrev LiftCategory (B : FiniteLevelSets U I) (x : (A.passesSome U).Elements) :=
  StructuredArrow x (mapElements (Y := A.passesSome U) (paramProj I) (A.forgetTests B))

def cutScaleAt (z : LiftCategory B x) := z.right.1.1

def swap (z : LiftCategory B x) (i : I)
    (hi : A.PassesAll (B.set i) z.right.2.val) : LiftCategory B x :=
  StructuredArrow.mk (Y := (A.testDiagram B).elementsMk (i, z.right.1.2) ⟨_, hi⟩) z.hom

variable [Quiver.IsThin I]

lemma liftCategory_ext {z w : LiftCategory B x} (f g : z ⟶ w)
    (e : f.right.hom.2 = g.right.hom.2) : f = g :=
  StructuredArrow.hom_ext _ _
    (CategoryTheory.Functor.Elements.Hom.ext (CategoryTheory.Prod.hom_ext (Subsingleton.elim ..) e))

omit [Quiver.IsThin I] in
def swapMap {z w : LiftCategory B x} {i j : I} {hi hj} (f : z ⟶ w) (g : i ⟶ j) :
    swap z i hi ⟶ swap w j hj :=
  StructuredArrow.homMk
    ⟨⟨g, f.right.hom.2⟩, by
      have q := congrArg Subtype.val f.right.map_val
      exact Subtype.ext q⟩
    (StructuredArrow.w f)

structure LevelChoice (B : FiniteLevelSets U I) (x : (A.passesSome U).Elements) where
  idx : LiftCategory B x → I
  ok (z) : A.PassesAll (B.set (idx z)) z.right.2.val
  arrow {z w} : (z ⟶ w) → (idx z ⟶ idx w)

def LevelChoice.functor (R : LevelChoice B x) : LiftCategory B x ⥤ LiftCategory B x where
  obj z := swap z (R.idx z) (R.ok z)
  map f := swapMap f (R.arrow f)
  map_id _ := liftCategory_ext _ _ rfl
  map_comp _ _ := liftCategory_ext _ _ rfl

def LevelChoice.between (R T : LevelChoice B x)
    (g : ∀ z, R.idx z ⟶ T.idx z) : R.functor ⟶ T.functor where
  app z := swapMap (𝟙 z) (g z)
  naturality _ _ _ := liftCategory_ext _ _ rfl

def basicLevelChoice (B : FiniteLevelSets U I) (x : (A.passesSome U).Elements) :
    LevelChoice B x where
  idx := cutScaleAt
  ok z := z.right.2.prop
  arrow f := f.right.hom.1

def constantChoice (i : I) (hi : A.PassesAll (B.set i) x.2.val) : LevelChoice B x where
  idx _ := i
  ok z t ht := by
    have e : X.map z.hom.hom x.2.val = z.right.2.val :=
      congrArg Subtype.val z.hom.map_val
    rw [← e]
    exact A.map z.hom.hom.unop (hi t ht)
  arrow _ := 𝟙 _

def LevelChoice.join (R T : LevelChoice B x) : LevelChoice B x where
  idx z := B.copy (R.idx z) (T.idx z)
  ok z := by
    rw [B.copy_set]
    exact fun _ h => h.elim (R.ok z _) (T.ok z _)
  arrow f := B.drop (by
    rw [B.copy_set, B.copy_set]
    exact union_subset_union (B.map (R.arrow f)) (B.map (T.arrow f)))

lemma LevelChoice.zigzag (R T : LevelChoice B x) : Zigzag R.functor T.functor := by
  have a := (R.join T).between R (fun z => B.drop (by
    change _ ⊆ B.set (B.copy _ _)
    rw [B.copy_set]; exact subset_union_left))
  have b := (R.join T).between T (fun z => B.drop (by
    change _ ⊆ B.set (B.copy _ _)
    rw [B.copy_set]; exact subset_union_right))
  exact (.trans (.symm (.of_hom a)) (.of_hom b))

lemma liftCategory_aspheric (B : FiniteLevelSets U I) (x : (A.passesSome U).Elements) :
    Aspheric (LiftCategory B x) := by
  obtain ⟨i, hi⟩ := (HasPassingLevel.iff B _).mp x.2.prop
  let y := (A.testDiagram B).elementsMk (i, x.1) ⟨_, hi⟩
  let o : LiftCategory B x :=
    StructuredArrow.mk (Y := y) (𝟙 x)
  refine Aspheric.zigzag (i := o)
    (((basicLevelChoice B x).zigzag (constantChoice i hi)).trans (.symm (.of_hom ?_)))
  refine ⟨fun z => StructuredArrow.homMk
    ⟨⟨𝟙 i, z.hom.hom⟩, ?_⟩ rfl, ?_⟩
  · have e := congrArg Subtype.val z.hom.map_val
    exact Subtype.ext e
  · intro z w f
    exact liftCategory_ext _ _ (congrArg CategoryTheory.Functor.Elements.Hom.hom
        (StructuredArrow.w f).symm)

variable (A)

lemma forgetTests_total (B : FiniteLevelSets U I) :
    DiscreteHocolimEquiv (Y := A.passesSome U) (paramProj I) (A.forgetTests B) :=
  .of_homotopyFinal (liftCategory_aspheric B)

lemma resolve_iff [Descent] (B : FiniteLevelSets U I) :
    DiscreteHocolimEquiv (Y := X) (paramProj I) (A.aug B) ↔ Resolves (A.paramProjIn U) :=
  ((A.forgetTests_total B).then_iff (Z := X) (𝟭 _) (A.forgetTestsIn U ≫ A.paramProjIn U)).trans
    (Resolves.then_iff (A.forgetTestsIn_ps) (A.paramProjIn U))

theorem resolve [Descent] (B : FiniteLevelSets U I)
    (h : ShrinksIntoImage (A.paramProjIn U)) :
    DiscreteHocolimEquiv (Y := X) (paramProj I) (A.aug B) :=
  (A.resolve_iff B).mpr (Descent.shrinking _ (fun _ _ _ => Subtype.ext) h)

omit [Quiver.IsThin I]

/-- Natural homotopy preserving all valid levels. -/
structure Deformation where
  T : Topology.Prism
  s : T
  t : T
  deform {P : Topology.Prism} (x : X.obj (op P)) : X.obj (op (P.prod T))
  natural {P Q : Topology.Prism} (r : Q ⟶ P) (x : X.obj (op P)) :
    X.map (Topology.Prism.prodMap r (𝟙 T)).op (deform x) = deform (X.map r.op x)
  start {P : Topology.Prism} (x : X.obj (op P)) :
    X.map (Topology.Prism.onLeft P s).op (deform x) = x
  keep {P : Topology.Prism} {x : X.obj (op P)} {q} : A.ok q x → A.ok q (deform x)

namespace Deformation

variable {A} (g : LevelTest.Deformation A)

def finish (x : X.obj (op P)) : X.obj (op P) :=
  X.map (Topology.Prism.onLeft P g.t).op (g.deform x)

lemma locallyPasses {x : X.obj (op P)} (hx : A.LocallyPasses U x) :
    A.LocallyPasses U (g.deform x) := by
  intro p
  obtain ⟨_, hV, hp, h⟩ := hx (Topology.Prism.fst _ _ p)
  refine ⟨_, hV.preimage (prism_continuous (Topology.Prism.fst ..)), hp, ?_⟩
  intro Q r hr
  obtain ⟨t, ht, k⟩ := h Q (r ≫ Topology.Prism.fst ..)
    (range_subset_iff.mpr fun q => hr (mem_range_self q))
  have f := A.map (Topology.Prism.liftProd (𝟙 Q) (r ≫ Topology.Prism.snd ..)) (g.keep k)
  rw [← g.natural, ← X.map_comp_apply] at f
  exact ⟨t, ht, f⟩

end Deformation

lemma shrinks {K : Type*} {L : Filter K} [L.NeBot]
    (g : K → LevelTest.Deformation A)
    (h : ∀ (P : Topology.Prism) (x : X.obj (op P)), ∀ᶠ k in L, A.LocallyPasses U ((g k).finish x)) :
    ShrinksIntoImage (A.paramProjIn U) := by
  intro ι _ P x
  obtain ⟨k, h⟩ := (Filter.eventually_all.mpr (fun i => h _ (x i))).exists
  exact ⟨{
    T := (g k).T
    s := (g k).s
    t := (g k).t
    deform i := (g k).deform (x i)
    natural i j r e := by rw [(g k).natural,e]
    start _ := (g k).start _
    finish i := A.hit_locallyPasses.mpr (h i)
    keep _ hx := A.hit_locallyPasses.mpr ((g k).locallyPasses (A.hit_locallyPasses.mp hx))
  }⟩

end LevelTest

end

end OAI.Geometry.Skein.CollaredCut

import OAI.CategoryTheory.DG.MatchingReplacement
import OAI.CategoryTheory.DG.SplitCofibrations

/-!
Functorial replacement imposes acyclic matching on a prescribed range of arities while preserving
singleton values.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open MorphismProperty MonoidalCategory

namespace SplitDiagram

section
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasLimitsOfSize.{0, 0} C] [HasCofFactorization C]

variable {J : Type u'} [Category.{v'} J] [HasProjections J]
variable {X : SplitDiagram J C}

attribute [local instance] SubsetDiagram.trivialFib_mul

variable [MatchingAcyclicity C]
variable {p : ℕ → Prop}

lemma AcyclicMatchingBelow.split (h : X.AcyclicMatchingBelow p) (hp : Antitone p) :
    ∀ ⦃x : J⦄, p (arity x) →
      ∀ ⦃a b : J⦄ {l : x ⟶ a} {r : x ⟶ b} (d : Cuts l r), trivialFib C (X.split d) := by
  refine @SubsetProbe.induction _ _ _ _ ?_
  intro I _ P hx a b l r d
  by_cases e : ProperCuts l r
  · refine P.properCases (motive := fun d => trivialFib C (X.split d.toCuts)) ?_ e
    intro s t c
    apply (h P).split hp _ c
    rwa [← P.arity_obj]
  · have := X.split_nonproper d e
    exact (trivialFib C).of_isIso _

lemma AcyclicMatching.split (h : X.AcyclicMatching) {x a b : J} {l : x ⟶ a} {r : x ⟶ b}
    (d : Cuts l r) :
    trivialFib C (X.split d) :=
  (h.below (fun _ => True)).split antitone_const trivial d

variable [Relative C] [CofCategory C]

lemma AcyclicMatching.segal (h : X.AcyclicMatching) : X.Segal :=
  fun _ _ _ _ _ d => trivialFib_weakEq (h.split d)

end

variable {J : Type} [SmallCategory J] [HasProjections J]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasLimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} C]

section
omit [HasLimitsOfSize.{0,0} C]
variable (J C)

abbrev SubsetEndofunctors :=
  (x : J) → PointedEndofunctor (SubsetDiagram (Slot x) C)

variable {J C}

variable [HasCofFactorization C]

lemma underlyingCof_attach (A : SubsetEndofunctors J C) (X : SplitDiagram J C)
    (hc : ∀ x : J, SubsetDiagram.pointwiseCof (Slot x) C ((A x).point.app
          ((SubsetProbe.canonical x).subsetDiagram X))) :
    underlyingCof J C (((tests J C).attach A).point.app X) :=
  (tests J C).attach_cell A cellular_underlyingCof X
    (fun x => (SubsetProbe.canonical x).underlyingCof_extend (hc x))

lemma trivial_attach [Relative C] [CofCategory C] (A : SubsetEndofunctors J C)
    (X : SplitDiagram J C)
    (hc : ∀ x : J, SubsetDiagram.pointwiseCof (Slot x) C ((A x).point.app
          ((SubsetProbe.canonical x).subsetDiagram X)))
    (hw : ∀ x, WeakEq ((A x).point.app ((SubsetProbe.canonical x).subsetDiagram X))) :
    WeakEq (((tests J C).attach A).point.app X) :=
  ((tests J C).attach_cell A cellular_trivial_underlyingCof X (fun x =>
    ⟨(SubsetProbe.canonical x).underlyingCof_extend (hc x), (SubsetProbe.canonical x).trivial_extend (hc x) (hw x)⟩)).2

end

variable {X Y : SplitDiagram J C}

section

variable [HasCofFactorization C]
variable (J C)

private def matchingSteps (p : ℕ → Prop) : SubsetEndofunctors J C :=
  fun _ => ⟨_, SubsetDiagram.toReplacement _ _ p⟩

private def matchingStep (p : ℕ → Prop) : PointedEndofunctor (SplitDiagram J C) :=
  (tests J C).attach (matchingSteps J C p)

def resolveMatching (p : ℕ → Prop) : SplitDiagram J C ⥤ SplitDiagram J C :=
  (matchingStep J C p).iterate.functor

variable {J C}

def matchingUnit (p : ℕ → Prop) : 𝟭 _ ⟶ resolveMatching J C p :=
  (matchingStep J C p).iterate.point

section
variable [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
  [PreservesColimitsOfShape ℕ (tensor C)]

lemma acyclicMatchingBelow_resolveMatching (p : ℕ → Prop) (X : SplitDiagram J C) :
    ((resolveMatching J C p).obj X).AcyclicMatchingBelow p := by
  refine AcyclicMatchingBelow.of_at (fun x => ?_)
  let Jc := tests J C
  have hs (Y : SplitDiagram J C) : FactorsThrough (fun R => R.AcyclicMatchingBelow p)
      ((Jc.R x).map ((matchingStep J C p).point.app Y)) := by
    obtain ⟨g, hg⟩ := Jc.attach_factors (matchingSteps J C p) Y x
    exact ⟨_, _, _, SubsetDiagram.replaceMatching_acyclicMatching p _, hg⟩
  exact (matchingStep J C p).factorsThrough_stage (Jc.R x)
    (SubsetDiagram.seqClosed_acyclicMatching p) X (fun _ => hs _)

lemma acyclicMatching_resolveMatching (X : SplitDiagram J C) :
    ((resolveMatching J C (fun _ => True)).obj X).AcyclicMatching :=
  (acyclicMatchingBelow_resolveMatching _ _).acyclicMatching

end

private lemma underlyingCof_matchingStep (p : ℕ → Prop) (X : SplitDiagram J C) :
    underlyingCof J C ((matchingStep J C p).point.app X) :=
  underlyingCof_attach (matchingSteps J C p) X (fun _ => SubsetDiagram.toReplacement_cof _ _)

lemma underlyingCof_matchingUnit (p : ℕ → Prop) (X : SplitDiagram J C) :
    underlyingCof J C ((matchingUnit p).app X) :=
  (matchingStep J C p).point_stage (𝟭 _) cellular_underlyingCof X
    (fun _ => underlyingCof_matchingStep _ _)

variable [MatchingAcyclicity C] [Relative C] [CofCategory C] [RelativeTensor C]

lemma weakEq_matchingUnit {p : ℕ → Prop} (hp : Antitone p) (h : X.SegalBelow p) :
    WeakEq ((matchingUnit p).app X) := by
  let A := matchingStep J C p
  have step : ∀ Y : SplitDiagram J C, Y.SegalBelow p → WeakEq (A.point.app Y) := fun Y hy =>
    trivial_attach (matchingSteps J C p) Y
      (fun _ => SubsetDiagram.toReplacement_cof _ _)
      (fun _ => SubsetDiagram.toReplacement_app_weakEq hp (hy.subsetDiagram _))
  have stay : ∀ n, ((A.stage n).obj X).SegalBelow p :=
    A.induction (fun Y => Y.SegalBelow p)
      (fun _ hy => (segalBelow_iff_weakEq (step _ hy) p).mp hy) h
  exact (A.point_stage (𝟭 _) cellular_trivial_underlyingCof X
    (fun n => ⟨underlyingCof_matchingStep _ _, step _ (stay n)⟩)).2

lemma Segal.weakEq_matchingUnit (h : X.Segal) :
    WeakEq ((matchingUnit (fun _ => True)).app X) :=
  SplitDiagram.weakEq_matchingUnit antitone_const (h.below _)

end

section
variable (J) {F : C ⥤ C} (eta : 𝟭 C ⟶ F)

private def subsetExtension : SubsetEndofunctors J C :=
  fun _ => ⟨_, SubsetDiagram.singletonInclusion _ _ eta⟩

def extendSingletons : SplitDiagram J C ⥤ SplitDiagram J C :=
  ((tests J C).attach (subsetExtension J eta)).functor

variable {J}

def extendUnit : 𝟭 _ ⟶ extendSingletons J eta :=
  ((tests J C).attach (subsetExtension J eta)).point

lemma extendUnit_factor (X : SplitDiagram J C) {x : J} (hx : arity x = 1) :
    ∃ g, eta.app (X.obj x) ≫ g = ((extendUnit eta).app X).app x := by
  let P := SubsetProbe.canonical x
  let s : Set (Slot x) := Set.univ
  have e : P.obj s = x := SubsetProbe.canonical_root x
  have hs : s.Nonempty ∧ ¬ s.Nontrivial := by
    constructor
    · rw [← Set.ncard_pos, ← P.arity_obj, e, hx]
      decide
    · rw [← P.block_multiple, e, hx]
      decide
  rw [← e]
  obtain ⟨i, hi⟩ := SubsetDiagram.singletonInclusion_subsingleton _ _ eta (P.subsetDiagram X) s hs
  obtain ⟨k, hk⟩ := (tests J C).attach_factors (subsetExtension J eta) X x
  refine ⟨i.hom ≫ k.app s, ?_⟩
  erw [← assoc, hi]
  exact congrArg (fun f => f.app s) hk

variable [HasCofFactorization C]

omit [HasColimitsOfSize.{0, 0} C] in
private lemma underlyingCof_subsetExtension (hc : ∀ x, cof C (eta.app x)) (y : J)
    (R : SubsetDiagram (Slot y) C) :
    SubsetDiagram.pointwiseCof (Slot y) C ((SubsetDiagram.singletonInclusion _ _ eta).app R) := by
  intro s
  by_cases h : s.Nonempty ∧ ¬ s.Nontrivial
  · obtain ⟨i, hi⟩ := SubsetDiagram.singletonInclusion_subsingleton _ _ eta R s h
    rw [← hi]
    exact (cof C).comp_mem _ _ (hc _) ((cof C).of_isIso _)
  · have := SubsetDiagram.singletonInclusion_other _ _ eta R s h
    exact (cof C).of_isIso _

lemma underlyingCof_extendUnit (hc : ∀ x, cof C (eta.app x)) (X : SplitDiagram J C) :
    underlyingCof J C ((extendUnit eta).app X) :=
  underlyingCof_attach (subsetExtension J eta) X (fun y => underlyingCof_subsetExtension eta hc y _)

variable [Relative C] [CofCategory C]

lemma weakEq_extendUnit (hc : ∀ x, cof C (eta.app x)) (hw : WeakEq eta) (X : SplitDiagram J C) :
    WeakEq ((extendUnit eta).app X) := by
  apply trivial_attach (subsetExtension J eta) X (fun y => underlyingCof_subsetExtension eta hc y _)
  intro y s
  let R := (SubsetProbe.canonical y).subsetDiagram X
  change WeakEq (((SubsetDiagram.singletonInclusion _ _ eta).app R).app s)
  by_cases h : s.Nonempty ∧ ¬ s.Nontrivial
  · obtain ⟨i, hi⟩ := SubsetDiagram.singletonInclusion_subsingleton _ _ eta R s h
    rw [← hi]
    exact (hw _).comp (WeakEq.iso _)
  · have := SubsetDiagram.singletonInclusion_other _ _ eta R s h
    exact WeakEq.iso _

end

namespace FactorNatTrans

variable {A : Type*} {D : Type*} [Category* A] [Category* D]
variable {M N : MorphismProperty D} (d : FunctorialFactorizationData M N)
variable {G F : A ⥤ D} (e : G ⟶ F)

def arrows : A ⥤ Arrow D where
  obj x := Arrow.mk (e.app x)
  map f := Arrow.homMk (G.map f) (F.map f) (e.naturality f)
  map_id _ := by ext <;> apply CategoryTheory.Functor.map_id
  map_comp _ _ := by ext <;> apply CategoryTheory.Functor.map_comp

def middle : A ⥤ D := arrows e ⋙ d.Z

def left : G ⟶ middle d e := Functor.whiskerLeft (arrows e) d.i

def right : middle d e ⟶ F := Functor.whiskerLeft (arrows e) d.p

lemma left_mem (x : A) : M ((left d e).app x) := d.hi ((arrows e).obj x)

lemma right_mem (x : A) : N ((right d e).app x) := d.hp ((arrows e).obj x)

@[reassoc]
lemma factor (x : A) : (left d e).app x ≫ (right d e).app x = e.app x :=
  d.fac_app (f := (arrows e).obj x)

end FactorNatTrans

variable [HasCofFactorization C]
variable (J) {F : C ⥤ C} (eta : 𝟭 C ⟶ F)

local notation "df" => functorialFactorizationData (cof C) (trivialFib C)
local notation "im" => FactorNatTrans.left df eta

def resolveDiagram : SplitDiagram J C ⥤ SplitDiagram J C :=
  extendSingletons J im ⋙ resolveMatching J C (fun _ => True)

variable {J}

def resolutionUnit : 𝟭 _ ⟶ resolveDiagram J eta :=
  extendUnit im ≫ Functor.whiskerLeft (extendSingletons J im) (matchingUnit (fun _ => True))

lemma underlyingCof_resolutionUnit (X : SplitDiagram J C) :
    underlyingCof J C ((resolutionUnit eta).app X) :=
  (underlyingCof J C).comp_mem _ _ (underlyingCof_extendUnit im (FactorNatTrans.left_mem df eta) X)
    (underlyingCof_matchingUnit _ _)

lemma acyclicMatching_resolveDiagram [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
    [PreservesColimitsOfShape ℕ (tensor C)] (X : SplitDiagram J C) :
    ((resolveDiagram J eta).obj X).AcyclicMatching :=
  acyclicMatching_resolveMatching ((extendSingletons J im).obj X)

lemma resolutionUnit_factor (X : SplitDiagram J C) {x : J} (hx : arity x = 1) :
    ∃ (z : C) (a : X.obj x ⟶ z) (b : z ⟶ F.obj (X.obj x))
      (g : z ⟶ ((resolveDiagram J eta).obj X).obj x),
      trivialFib C b ∧ a ≫ b = eta.app _ ∧ a ≫ g = ((resolutionUnit eta).app X).app x := by
  obtain ⟨k, hk⟩ := extendUnit_factor im X hx
  refine ⟨_, _, _, k ≫ ((matchingUnit (fun _ => True)).app _).app x,
    FactorNatTrans.right_mem df eta _, FactorNatTrans.factor df eta _, ?_⟩
  rw [← assoc, hk]
  rfl

variable [MatchingAcyclicity C] [Relative C] [CofCategory C] [RelativeTensor C]

lemma weakEq_resolutionUnit (w : WeakEq eta) (h : X.Segal) :
    WeakEq ((resolutionUnit eta).app X) := by
  have wm : WeakEq im := by
    intro x
    rw [← (trivialFib_weakEq (FactorNatTrans.right_mem df eta x)).left, FactorNatTrans.factor]
    exact w x
  have ws := weakEq_extendUnit im (FactorNatTrans.left_mem df eta) wm X
  have hs := (segalBelow_iff_weakEq ws _).mp (h.below (fun _ => True))
  exact ws.comp (weakEq_matchingUnit antitone_const hs)

lemma resolveDiagram_single (w : WeakEq eta) (h : X.Segal) (P : C → Prop)
    (good : ∀ c, P (F.obj c))
    (back : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, trivialFib C f → P b → P a)
    (forward : ∀ ⦃a b : C⦄ ⦃f : a ⟶ b⦄, WeakEq f → P a → P b)
    {x : J} (hx : arity x = 1) :
    P (((resolveDiagram J eta).obj X).obj x) := by
  obtain ⟨z, a, b, g, hb, e, k⟩ := resolutionUnit_factor eta X hx
  have wa : WeakEq a := by
    rw [← (trivialFib_weakEq hb).left, e]
    exact w _
  have wg : WeakEq g := by
    rw [← wa.right, k]
    exact weakEq_resolutionUnit eta w h x
  exact forward wg (back hb (good _))

end SplitDiagram

end

end OAI.CategoryTheory.DG

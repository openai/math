import OAI.CategoryTheory.DG.DerivedTensor
import OAI.CategoryTheory.DG.JointPushout
import OAI.CategoryTheory.DG.MatchingObject

/-!
Trivial fibrations to matching objects give absolute and relative lifting conditions for split
diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

universe v'' u''
open MonoidalCategory

section
variable {J : Type u'} [Category.{v'} J] [HasProjections J]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {I : Type} [Finite I]
variable {K : Type u''} [Category.{v''} K] [HasProjections K]
variable {F : K ⥤ J} {X Y : SplitDiagram J C} {p q : ℕ → Prop}

namespace SubsetProbe

lemma split (P : SubsetProbe I J) (X : SplitDiagram J C) {s a b : Set I} (d : ProperSplit s a b) :
    (P.subsetDiagram X).split d = X.split (P.cuts d.toDisjointUnion) :=
  rfl

lemma block_multiple (P : SubsetProbe I J) (s : Set I) :
    1 < arity (P.obj s) ↔ s.Nontrivial := by
  rw [P.arity_obj, Set.one_lt_ncard_iff]
  exact ⟨fun ⟨i, j, hi, hj, n⟩ => ⟨i, hi, j, hj, n⟩, fun ⟨i, hi, j, hj, n⟩ => ⟨i, j, hi, hj, n⟩⟩

end SubsetProbe

namespace SplitDiagram

theorem split_nonproper (X : SplitDiagram J C) :
    ∀ ⦃x a b : J⦄ {l : x ⟶ a} {r : x ⟶ b} (c : Cuts l r),
      ¬ ProperCuts l r → IsIso (X.split c) := by
  refine @SubsetProbe.cutInduction J _ _ _ ?_
  intro I _ P a b d
  induction d using DisjointUnion.byParts with
  | head =>
    intro
    rw [← P.apart _ (.emptyLeft _), SubsetDiagram.decompose_emptyLeft_eq]
    infer_instance
  | tail =>
    intro
    rw [← P.apart _ (.emptyRight _), SubsetDiagram.decompose_emptyRight_eq]
    infer_instance
  | parts e => exact fun h => (h (P.proper e)).elim

section

variable [Relative C]

def SegalBelow (X : SplitDiagram J C) (p : ℕ → Prop) : Prop :=
  ∀ ⦃x : J⦄, p (arity x) →
    ∀ ⦃a b : J⦄ {l : x ⟶ a} {r : x ⟶ b} (c : Cuts l r), WeakEq (X.split c)

lemma Segal.below (h : X.Segal) (p : ℕ → Prop) : X.SegalBelow p :=
  by intro _ _ _ _ _ _ c; exact h c

lemma SegalBelow.segal (h : X.SegalBelow (fun _ => True)) : X.Segal :=
  fun _ => h trivial

lemma SegalBelow.subsetDiagram (h : X.SegalBelow p) (P : SubsetProbe I J) :
    (P.subsetDiagram X).SegalBelow p := by
  intro s hs a b d
  exact h (by rwa [P.arity_obj]) (P.cuts d.toDisjointUnion)

variable [RelativeTensor C]

lemma split_weakEq_iff (f : X ⟶ Y)
    {x a b : J} {l : x ⟶ a} {r : x ⟶ b} (c : Cuts l r)
    (hx : WeakEq (f.app x)) (ha : WeakEq (f.app a)) (hb : WeakEq (f.app b)) :
    WeakEq (X.split c) ↔ WeakEq (Y.split c) := by
  rw [← hx.right, f.split c, (ha.tensor hb).left]

lemma segalBelow_iff_weakEq {f : X ⟶ Y} (hf : WeakEq f) (p : ℕ → Prop) :
    X.SegalBelow p ↔ Y.SegalBelow p :=
  ⟨fun h _ hx _ _ _ _ c => (split_weakEq_iff f c (hf _) (hf _) (hf _)).mp (h hx c),
    fun h _ hx _ _ _ _ c => (split_weakEq_iff f c (hf _) (hf _) (hf _)).mpr (h hx c)⟩

end

variable [HasLimitsOfSize.{0, 0} C] [HasCofFactorization C]

def AcyclicMatching (X : SplitDiagram J C) : Prop :=
  ∀ ⦃I : Type⦄ [Finite I] (P : SubsetProbe I J), (P.subsetDiagram X).AcyclicMatching

def AcyclicMatchingBelow (X : SplitDiagram J C) (p : ℕ → Prop) : Prop :=
  ∀ ⦃I : Type⦄ [Finite I] (P : SubsetProbe I J), (P.subsetDiagram X).AcyclicMatchingBelow p

lemma AcyclicMatching.below (h : X.AcyclicMatching) (p : ℕ → Prop) : X.AcyclicMatchingBelow p :=
  fun _ _ P _ _ hx => h P hx

lemma AcyclicMatchingBelow.acyclicMatching (h : X.AcyclicMatchingBelow (fun _ => True)) :
    X.AcyclicMatching :=
  fun _ _ P _ hx => h P trivial hx

lemma AcyclicMatching.pull (h : X.AcyclicMatching) (t : PreservesSlots F) :
    (t.pullObj X).AcyclicMatching :=
  fun _ _ P => h (P.post t)

lemma AcyclicMatchingBelow.of_at
    (h : ∀ x : J, ((SubsetProbe.canonical x).subsetDiagram X).AcyclicMatchingBelow p) :
    X.AcyclicMatchingBelow p := by
  intro I _ P s hs hn
  have e : (SubsetProbe.canonical (P.obj s)).obj Set.univ = P.obj s := SubsetProbe.canonical_root _
  rw [P.trivialFib_comparison_iff _ X e.symm]
  apply h
  · rwa [← (SubsetProbe.canonical _).arity_obj, e, P.arity_obj]
  · rwa [← (SubsetProbe.canonical _).block_multiple, e, P.block_multiple]

variable (J C) in
def matchingTrivialFib : MorphismProperty (SplitDiagram J C) :=
  fun _ _ f => ∀ ⦃I : Type⦄ [Finite I] (P : SubsetProbe I J), SubsetDiagram.matchingTrivialFib I C
    ((P.subsetDiagramFunctor C).map f)

abbrev Hom.matchingTrivialFib (f : X ⟶ Y) : Prop := SplitDiagram.matchingTrivialFib J C f

variable {f : X ⟶ Y}

lemma matchingTrivialFib_pull (hf : matchingTrivialFib J C f) (t : PreservesSlots F) :
    matchingTrivialFib K C ((t.pull C).map f) :=
  fun _ _ P => hf (P.post t)

lemma matchingTrivialFib_of_at
    (h : ∀ x : J, SubsetDiagram.matchingTrivialFib (Slot x) C
        (((SubsetProbe.canonical x).subsetDiagramFunctor C).map f)) :
    matchingTrivialFib J C f := by
  intro I _ P s
  rw [P.trivialFib_relativeMap_iff _ f (SubsetProbe.canonical_root (P.obj s)).symm]
  exact h _ _

lemma matchingTrivialFib_trivialFib_app [MatchingAcyclicity C] (hf : matchingTrivialFib J C f)
    (x : J) :
    trivialFib C (f.app x) := by
  induction x using SubsetProbe.induction with
  | step I P => exact SubsetDiagram.matchingTrivialFib_trivialFib_app (hf P) Set.univ

lemma matchingTrivialFib_weakEq [MatchingAcyclicity C] [Relative C] [CofCategory C]
    (hf : matchingTrivialFib J C f) :
    WeakEq f :=
  fun x => trivialFib_weakEq (matchingTrivialFib_trivialFib_app hf x)

instance : (matchingTrivialFib J C).IsStableUnderRetracts where
  of_retract r h := fun _ _ P => MorphismProperty.of_retract (r.map (P.subsetDiagramFunctor C)) (h P)

end SplitDiagram

end

variable {J : Type} [SmallCategory J] [HasProjections J]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasLimitsOfSize.{0, 0} C]

structure MatchingFactor (X : SplitDiagram J C) where
  I : Type
  [finite : Finite I]
  [nonempty : Nonempty I]
  subsetProbe : SubsetProbe I J
  obj : C
  inclusion : X.obj subsetProbe.root ⟶ obj
  split : obj ⟶ (subsetProbe.subsetDiagram X).matching Set.univ
  factor : inclusion ≫ split = (subsetProbe.subsetDiagram X).toMatching Set.univ

attribute [instance] MatchingFactor.finite MatchingFactor.nonempty

abbrev MatchingFactor.mark {X : SplitDiagram J C} (b : MatchingFactor X) : ActiveCat J :=
  ⟨b.subsetProbe.root⟩

structure MatchingAttachment (X : SplitDiagram J C) {κ : Type} (b : κ → MatchingFactor X) where
  out : SplitDiagram J C
  map : X ⟶ out
  attachMap (i : κ) : (b i).obj ⟶ out.obj (b i).subsetProbe.root
  jointPushout : JointPushout (fun i => (evaluation _ _).obj (b i).mark)
    (fun _ => 𝟙 _) (fun i => (b i).inclusion) ((SplitDiagram.forget J C).map map) attachMap
  tip (i : κ) :
    attachMap i ≫ ((b i).subsetProbe.subsetDiagram out).toMatching Set.univ =
      (b i).split ≫ (((b i).subsetProbe.subsetDiagramFunctor C).map map).matching Set.univ

namespace MatchingAttachment

attribute [reassoc] MatchingFactor.factor MatchingAttachment.tip

variable {X : SplitDiagram J C} {κ : Type} {b : κ → MatchingFactor X} (P : MatchingAttachment X b)

@[reassoc]
lemma comm (i : κ) : (b i).inclusion ≫ P.attachMap i = P.map.app (b i).subsetProbe.root :=
  (P.jointPushout.w i).symm.trans (id_comp _)

abbrev Indices (b : κ → MatchingFactor X) (x : J) :=
  (i : κ) × ((b i).mark ⟶ (⟨x⟩ : ActiveCat J))

/-- The field at x is a simultaneous attachment along active-arrow translates. -/
lemma square (x : J) :
    JointPushout (fun _ : Indices b x => 𝟭 C)
      (fun r => X.map r.2.active)
      (fun r => (b r.1).inclusion)
      (P.map.app x)
      (fun r => P.attachMap r.1 ≫ P.out.map r.2.active) := by
  have h := P.jointPushout.atObject ⟨x⟩
  simp only [id_comp] at h
  exact h

end MatchingAttachment

end

end OAI.CategoryTheory.DG

import OAI.CategoryTheory.DG.PointedDiagrams
import OAI.CategoryTheory.DG.SplitCofibrations

/-!
Corepresentability of object evaluation lifts chosen objects along transformations surjective on
objects.
-/

/-! A single object at any vertex of a `DG.DGCat` `SplitDiagram` is representable. Thus we can
lift it functorially through a componentwise-surjective transformation, in particular
through `augmentation`. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory Limits

namespace SubsetIndex

variable {I : Type} [Finite I] (X : SplitDiagram (SubsetIndex I) DG.DGCat)
    (x : (X.obj ⟨Set.univ⟩).Obj) {s a b : Set I}

omit [Finite I] in
private lemma part (s : Set I) : DisjointUnion Set.univ sᶜ s :=
  ⟨disjoint_compl_left, by simp⟩

private def label (s : Set I) : (X.obj ⟨s⟩).Obj :=
  ((X.split (cuts (part s))).obj x).2

private lemma label_snd (h : DisjointUnion s a b) :
    ((X.split (cuts h)).obj (label X x s)).2 = label X x b := by
  have g : DisjointUnion bᶜ sᶜ a := ⟨Set.disjoint_left.mpr fun _ hn ha => hn (h.left_sub ha), by
    rw [← h.union_eq]
    have := Set.disjoint_left.mp h.disj
    grind⟩
  have e := X.coassoc (cuts g) (cuts h) (cuts (part b)) (cuts (part s)) rfl rfl rfl
  exact congrArg (fun f => (f.obj x).2.2) e.symm

private lemma label_fst (h : DisjointUnion s a b) :
    ((X.split (cuts h)).obj (label X x s)).1 = label X x a :=
  (congrArg (fun f => (f.obj (label X x s)).2)
    (X.flip (cuts h)).symm).trans (label_snd X x h.flip)

def pointMap : DGLocalization.unitDiagram (SubsetIndex I) ⟶ X where
  app s := DGCat.point (label X x s.val)
  natural {i j} {g} h := by
    obtain rfl := eq_active h
    obtain rfl : g = 𝟙 i := rfl
    rw [SplitDiagram.map_id, SplitDiagram.map_id, id_comp, comp_id]
  unit _ := DGCat.unit_ext rfl
  split c := DGCat.unit_ext (let h := (cuts_iff _ _).mp c; Prod.ext (label_fst X x h) (label_snd X x h))

theorem eval_pointMap : ((pointMap X x).app ⟨Set.univ⟩).obj () = x :=
  congrArg (fun f => (f.obj x).2)
    (X.cons (cuts (part Set.univ)) rfl ((empty_iff _).mpr (Set.compl_univ)))

theorem pointMap_eval (f : DGLocalization.unitDiagram (SubsetIndex I) ⟶ X) :
    pointMap X ((f.app ⟨Set.univ⟩).obj ()) = f := by
  refine SplitDiagram.Hom.ext (funext fun i => DGCat.unit_ext ?_)
  exact congrArg (fun g => (g.obj ()).2) (f.split (cuts (part i.val)))

end SubsetIndex

variable {J : Type} [SmallCategory J] [HasProjections J]

namespace SplitDiagram

structure CorepresentsObjects (x : J) where
  diagram : SplitDiagram J DG.DGCat
  universalObj : (diagram.obj x).Obj
  bijective (X : SplitDiagram J DG.DGCat) : Function.Bijective (fun f : diagram ⟶ X => (f.app x).obj universalObj)

variable [HasColimitsOfSize.{0, 0} DG.DGCat]

def objectCorepresentative (x : J) : CorepresentsObjects x := by
  induction x using SubsetProbe.induction
  rename_i I inst P
  let t := P.preservesSlots
  let R := t.pull DG.DGCat
  let ad := t.splitExtensionAdj DG.DGCat
  let pin := DGLocalization.unitDiagram (SubsetIndex I)
  refine ⟨(t.splitExtension DG.DGCat).obj pin, ((ad.unit.app pin).app ⟨Set.univ⟩).obj (), ?_⟩
  intro X
  have h : Function.Bijective (fun f : pin ⟶ R.obj X => (f.app ⟨Set.univ⟩).obj ()) :=
    ⟨Function.LeftInverse.injective (SubsetIndex.pointMap_eval _), fun b => ⟨_, SubsetIndex.eval_pointMap _ b⟩⟩
  have h := h.comp (ad.homEquiv pin X).bijective
  simp only [Function.comp_def, Adjunction.homEquiv_unit] at h
  exact h

variable [HasLimitsOfSize.{0, 0} DG.DGCat] [HasCofFactorization DG.DGCat]
  [MatchingAcyclicity DG.DGCat]

abbrev SurjectiveTrivialFib : Prop :=
  ∀ {A B : DG.DGCat} {f : A ⟶ B}, trivialFib DG.DGCat f → Function.Surjective f.obj

variable (h : SurjectiveTrivialFib) {x : J} {X Y : SplitDiagram J DG.DGCat}

include h in
theorem exists_marks :
    ∃ s : ∀ (X : SplitDiagram J DG.DGCat), (X.obj x).Obj →
      (((replacement J DG.DGCat).obj X).obj x).Obj,
      (∀ (X : SplitDiagram J DG.DGCat) a, ((augmentation.app X).app x).obj (s X a) = a) ∧
      (∀ (X Y : SplitDiagram J DG.DGCat) (f : X ⟶ Y) a, (((replacement J DG.DGCat).map f).app x).obj
          (s X a)
         = s Y ((f.app x).obj a)) := by
  let w := objectCorepresentative x
  let F := replacement J DG.DGCat
  obtain ⟨b, e⟩ := h (objectwiseTrivialFib_augmentation w.diagram x) w.universalObj
  choose g hg using fun X => (w.bijective X).2
  refine ⟨fun X a => ((F.map (g X a)).app x).obj b, ?_, ?_⟩
  · intro X a
    refine (congrArg (fun u => (u.app x).obj b) (augmentation.naturality (g X a))).trans ?_
    exact (congrArg ((g X a).app x).obj e).trans (hg X a)
  · intro X Y f a
    dsimp only
    suffices h : g Y ((f.app x).obj a) = g X a ≫ f by rw [h, F.map_comp]; rfl
    exact (w.bijective Y).1 ((hg Y _).trans (congrArg (f.app x).obj (hg X a).symm))

def liftObject (h : SurjectiveTrivialFib) (X : SplitDiagram J DG.DGCat) {x : J}
    (a : (X.obj x).Obj) :=
  (exists_marks h).choose X a

theorem augmentation_liftObject (a : (X.obj x).Obj) :
    ((augmentation.app X).app x).obj (liftObject h X a) = a :=
  (exists_marks h).choose_spec.1 X a

theorem map_liftObject (f : X ⟶ Y) (a : (X.obj x).Obj) :
    (((replacement J DG.DGCat).map f).app x).obj (liftObject h X a)
      = liftObject h Y ((f.app x).obj a) :=
  (exists_marks h).choose_spec.2 X Y f a

end SplitDiagram

end

end OAI.CategoryTheory.DG

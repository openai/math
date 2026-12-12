import OAI.CategoryTheory.DG.ActiveInclusions
import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.CategoryTheory.DG.CoconeRestriction
import OAI.CategoryTheory.DG.SeamComparison
import OAI.Geometry.ExoticSphere.EasternComparison.KernelCompatibility
import OAI.Geometry.ExoticSphere.EasternComparison.MatchedDiagrams

/-!
Restricting a Segal presentation to the acting variables preserves the marking and gives the induced
action on a paired object.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SplitSeam.Slot
open _root_.CategoryTheory Category

section
variable {C : Type}

@[elab_as_elim] theorem consInduction {P : TermContext C → Prop}
    (nil : P ctx⟦⟧) (cons : ∀ (a : C) (x : TermContext C), P x → P (x.cons a))
    (x : TermContext C) : P x := by
  rcases x with ⟨n, v⟩
  induction n with
  | zero =>
    have : v = (ctx⟦⟧ : TermContext C).color := funext fun i => Fin.elim0 i
    rw [this]
    exact nil
  | succ n ih =>
    let y : TermContext C := ⟨n, fun i => v i.succ⟩
    have : v = (y.cons (v 0)).color :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [this]
    exact cons (v 0) y (ih _)

end

variable {d : SplitSeam.{0}} {p : d.Node}

def AlgebraContext (p : d.Node) (x : TermContext (basepointDiagram p).Slot) :=
  ∀ i, x.color i = arrow () ()

lemma AlgebraContext.subsingleton {x} (h : AlgebraContext p x) (i j : ctx⟦⟧ ⟶ x) :
    i = j := by
  induction x using consInduction with
  | nil => exact ext_arrow (fun i => Fin.elim0 i)
  | cons a x ih =>
    obtain rfl : a = arrow () () := h ⟨0, Nat.zero_lt_succ _⟩
    refine TermContext.ext_cut (ContextPartition.first _ _).cuts ?_ ?_
    · have e := algebra_unit (d := basepointDiagram p) (fun _ _ => ⟨Empty.elim⟩) ()
      exact (e _).trans (e _).symm
    · exact ih (fun k => h k.succ) _ _

open OAI.CategoryTheory.DG.HasObjectLabels
attribute [local instance] emptyContextNaming

lemma activeDiagram_inj {C : Type} [SubstitutionSystem.{0} C] {x l r : TermContext C} {g : x ⟶ l}
    {h : x ⟶ r}
    (P : SplitDiagram (TermContext C) DGCat) (c : Cuts g h) :
    Function.Injective ((labelledDiagram P).split c).obj := by
  intro i j e
  exact TermContext.ext_cut c (congrArg Prod.fst e) (congrArg Prod.snd e)

namespace SegalReplacement

variable {F : DGDiagram d}

/-- Factoring through pure degeneracies. -/
structure ConstantOnAlgebra (K : SegalReplacement p F) : Prop where
  constant {x} (w : AlgebraContext p x) (i j : (K.Y.obj x).Obj) :
    (K.comparisonMap.app x).obj i = (K.comparisonMap.app x).obj j

  obj_eq {x l r} {g : x ⟶ l} {h : x ⟶ r} (c : Cuts g h) (w : AlgebraContext p l)
      {i j : (K.Y.obj x).Obj}
      (e : ((K.Y.split c).obj i).2 = ((K.Y.split c).obj j).2) :
    (K.comparisonMap.app x).obj i = (K.comparisonMap.app x).obj j

lemma constantOfFactorization {K : SegalReplacement p F}
    (u : K.Y ⟶ labelledDiagram (restrictAtPoint p F))
    (fac : K.comparisonMap = u ≫ labelInclusion _) :
    K.ConstantOnAlgebra := by
  constructor
  · intro x w i j
    rw [fac]
    exact congrArg ((labelInclusion (restrictAtPoint p F)).app x).obj
      (w.subsingleton ((u.app x).obj i) ((u.app x).obj j))
  · intro x l r g h c w i j e
    rw [fac]
    refine congrArg ((labelInclusion (restrictAtPoint p F)).app x).obj
      (show (u.app x).obj i = (u.app x).obj j from activeDiagram_inj _ c ?_)
    refine (DGCat.obj_congr (u.split c) i).trans
      (Eq.trans (Prod.ext ?_ ?_) (DGCat.obj_congr (u.split c).symm j))
    · exact w.subsingleton _ _
    · exact congrArg (u.app r).obj e

lemma exists_constantReplacement [ContinuousTensor DGCat] [MatchingAcyclicity DGCat]
    (p : d.Node) (s : F.Segal) :
    ∃ K : SegalReplacement p F, K.ConstantOnAlgebra := by
  let P := labelledDiagram (restrictAtPoint p F)
  have sm : (restrictAtPoint p F).Segal :=
    fun _ _ _ _ _ c => s ((basepointInclusion p).wordMap.rename.preservesSlots.cuts c)
  have h : (restrictDiagram P).Segal := fun _ _ _ _ _ c =>
    activeDiagram_segal sm ((basepointDiagram p).includeOpen.wordMap.rename.preservesSlots.cuts c)
  obtain ⟨W⟩ := segalPresentation h

  let K : SegalReplacement p F := {
    Y := W.Y
    normalized := W.normalized
    segal := W.segal
    cocone := W.cocone
    comparisonMap := W.comparison ≫ labelInclusion _
    fullyFaithfulAlgebra := (W.fullyFaithful ctx⟦arrow () ()⟧).comp (fullyFaithful_pointer _ _)
    west := fun i => (W.fullyFaithful ctx⟦Slot.west i ()⟧).comp (fullyFaithful_pointer _ _)
    east := fun j => (W.fullyFaithful ctx⟦Slot.east j ()⟧).comp (fullyFaithful_pointer _ _)
    generatesAlgebra := W.marksGenerate.unit (fun _ _ => ⟨Empty.elim⟩) ()
  }
  exact ⟨K, constantOfFactorization W.comparison rfl⟩

end SegalReplacement

lemma SegalReplacement.fullyFaithful_algebraContext {F : DGDiagram d} (K : SegalReplacement p F)
    (s : F.Segal)
    {x} (w : AlgebraContext p x) : DGCat.QuasiFullyFaithful (K.comparisonMap.app x) := by
  have sm : (restrictAtPoint p F).Segal :=
    fun _ _ _ _ _ c => s ((basepointInclusion p).wordMap.rename.preservesSlots.cuts c)
  induction x using consInduction with
  | nil =>
    let e : IsEmpty (HasSlots.Slot (ctx⟦⟧ : TermContext (basepointDiagram p).Slot)) :=
      ⟨fun i => Fin.elim0 i⟩
    refine DGCat.QuasiFullyFaithful.left ?_ (DGCat.qff_iso ((restrictAtPoint p F).unit e).hom)
    rw [K.comparisonMap.unit]
    exact DGCat.qff_iso _
  | cons a x ih =>
    obtain rfl : a = arrow () () := w ⟨0, Nat.zero_lt_succ _⟩
    refine DGCat.QuasiFullyFaithful.left ?_ (sm (ContextPartition.first _ _).cuts).1
    rw [K.comparisonMap.split]
    exact (K.segal _).1.comp (K.fullyFaithfulAlgebra.tensor (ih fun k => w k.succ))

end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

private lemma comp_obj_eq {A B C : DGCat} {u : A ⟶ B} {v : B ⟶ C} {x y : A.Obj}
    (e : u.obj x = u.obj y) : (u ≫ v).obj x = (u ≫ v).obj y := congrArg v.obj e

open OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SplitSeam.Slot

variable {d : SplitSeam.{0}} {F : DGDiagram d} {p : d.Node}

namespace SegalReplacement

variable (K : SegalReplacement p F) (k : d.Pair)

abbrev diagramComparison : SplitDiagram.SeamMap (basepointInclusion p) K.Y F := K.comparisonMap

abbrev restrictedSeam := (basepointPair p k).seam K.Y

def seamComparison :
    SplitDiagram.BoundaryMap (basepointInclusion p).toChange (K.restrictedSeam k) (k.seam F) :=
  K.diagramComparison.boundaryMap (basepointPair p k) k.opens

theorem segalCofibrant :
    (K.restrictedSeam k).SegalCof :=
  let h : K.Y.SegalCof := ⟨K.segal, fun _ _ _ a r e => K.normalized.insertion a r e⟩
  h.pull _

theorem algebraContext (x : OrderedContext (PathColor Unit)) :
    AlgebraContext p ((basepointPair p k).functor.obj ((PathColor.seam _).obj x)) := by
  intro i
  change (((PathColor.seam (basepointDiagram p).toSeam).obj x).blocks
      (basepointPair p k).block).color i = _
  rw [TermContext.color_blocks]

  have a :
      ∀ j : Fin 1, (ctx⟦arrow () ()⟧ : TermContext (basepointDiagram p).Slot).color j =
        arrow () () :=
    Fin.cases rfl fun i => Fin.elim0 i
  exact a _

lemma step_fullyFaithful_chord (s : F.Segal) (x) :
    DGCat.QuasiFullyFaithful ((K.seamComparison k).paths.app x) := by
  rw [seamComparison, SplitDiagram.SeamMap.boundaryMap_paths, SplitDiagram.Hom.appAt_eq]
  exact (K.fullyFaithful_algebraContext s (algebraContext k x)).comp (DGCat.qff_iso _)

lemma step_constant_chord (n : K.ConstantOnAlgebra) (x i j) :
    ((K.seamComparison k).paths.app x).obj i = ((K.seamComparison k).paths.app x).obj j := by
  rw [seamComparison, SplitDiagram.SeamMap.boundaryMap_paths, SplitDiagram.Hom.appAt_eq]
  exact comp_obj_eq (n.constant (algebraContext k x) i j)

lemma preservesMarks (n : K.ConstantOnAlgebra) :
    PreservesMarks (K.seamComparison k).paths.doubled := fun x i =>
  ⟨ConstantRestriction.unitObj _, K.step_constant_chord k n ((PathColor.double _).obj x) i _⟩

lemma preservesMarksModuleDiagram (n : K.ConstantOnAlgebra) :
    PreservesMarksModuleDiagram (K.seamComparison k).moduleDiagram := by
  intro x i
  let X := (K.restrictedSeam k).moduleDiagram
  let r := VertexString.CutAt.finish x
  let j := ((X.split r).obj i).2
  have e : ((X.split r).obj ((X.map (unaryInclusion true x)).obj j)).2 = ((X.split r).obj i).2 := by
    have h := ConstantRestriction.mapAtVertex_split X r j
    rw [ConstantRestriction.mapAtVertex_unaryInclusion X x] at h
    have t := congrArg Prod.snd h; exact t
  refine ⟨j, ?_⟩
  rw [seamComparison, SplitDiagram.SeamMap.boundaryMap_moduleDiagram, SplitDiagram.Hom.appAt_eq]
  let s := (basepointDiagram p).toSeam
  exact comp_obj_eq
    (n.obj_eq ((basepointPair p k).preservesCuts.cuts (s.palindrome.cuts r))
      (algebraContext k ((PathColor.double _).obj x)) e.symm)

abbrev comparisonMapPair :=
  K.comparisonMap.app ctx⟦Slot.west k.west (), Slot.east k.east ()⟧

lemma step_weakEquivalence (s : F.Segal) (a : Generation F p) :
    WeakEq ((K.seamComparison k).moduleDiagram.atVertex ()) := by
  have sm : (restrictAtPoint p F).Segal :=
    fun _ _ _ _ _ c => s ((basepointInclusion p).wordMap.rename.preservesSlots.cuts c)
  change WeakEq (K.comparisonMapPair k)
  apply (WeakEq.left (sm (ContextPartition.first _ _).cuts)).1
  rw [comparisonMapPair, K.comparisonMap.split]
  exact WeakEq.comp (K.segal _) ((K.weakEquivalence_comparisonMapW (a.west _)).tensor
      (K.weakEquivalence_comparisonMapE (a.east _)))

lemma step_fullyFaithful_moduleDiagram (s : F.Segal) (a : Generation F p) (x) :
    DGCat.QuasiFullyFaithful ((K.seamComparison k).moduleDiagram.app x) := by
  let r := VertexString.CutAt.finish x
  refine DGCat.QuasiFullyFaithful.left ?_
    (((s.pull k.preservesCuts).moduleDiagram (r.relabel (constantAt p))).1)
  rw [(K.seamComparison k).moduleDiagram.maps.split]
  exact ((K.segal.pull _).moduleDiagram r).1.comp
    ((K.step_fullyFaithful_chord k s ((PathColor.double _).obj x)).tensor (K.step_weakEquivalence k s a).1)

end SegalReplacement

variable {s t : Seam.{0}} {j : s.Change t}
    {P : SplitDiagram (TermContext s.Color) DGCat} {Q Q' : SplitDiagram (TermContext t.Color) DGCat}

def changeTarget (u : SplitDiagram.BoundaryMap j P Q) (e : Q = Q') :
    SplitDiagram.BoundaryMap j P Q' where
  app x := (congrArg (fun R => R.obj (j.wordMap.rename.functor.obj x)) e) ▸ u.app x
  natural _ := by cases e; exact u.natural _
  unit _ := by cases e; exact u.unit _
  split _ := by cases e; exact u.split _

end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace EasternComparison
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

def ExtendsFullyFaithful (L : PathRepFunctor) : Prop :=
  ∀ {V W : Type} {j : V → W} {X : PathColor.Diagram V} {Y : PathColor.Diagram W}
    (_ : X.SegalCof) (_ : Y.SegalCof) (u : PathColor.DiagramMap j X Y),
    (∀ x, DGCat.QuasiFullyFaithful (u.app x)) → (L.map u).Quasi

namespace SegalReplacement
variable {d : SplitSeam.{0}} {p : d.Node} {F : DGDiagram d} (K : SegalReplacement p F)
  (k : d.Pair)
  {Q : SplitDiagram (TermContext d.toSeam.Color) DGCat}
  {A : AlgebraDiagram d.Node DGCat} {X Y : ModuleDiagram A} {e : d.Node → ℤ}
  {L : PathRepFunctor}

abbrev targetComparison (eq : k.seam F = Q) := changeTarget (K.seamComparison k) eq

variable (eq : k.seam F = Q)
    (s : F.SegalCof) (a : Generation F p) (n : K.ConstantOnAlgebra)
    (ff : ExtendsFullyFaithful L)

include s a n ff

open OAI.CategoryTheory.DG.Seam

def restrictionLift (U : CoconeRestrictions L) (o : d.Closed)
    {S : Transposition (Q.algebraRep L) Q.moduleDiagram (Q.obj ctx⟦Color.join o⟧) e X Y}
    (cup : S.cocone = U.coaction (Q.joinCone o))
    (good : S.Hypotheses) :
    RestrictPoint.RestrictionLift S (U.coaction ((K.restrictedSeam k).joinCone o))
      ((K.targetComparison k eq).algebraRep L) (K.targetComparison k eq).moduleDiagram
      ((K.targetComparison k eq).app ctx⟦Color.join o⟧) := by
  subst Q
  have hs := K.segalCofibrant k
  let w := K.seamComparison k
  exact {
    coaction := by
      rw [cup]
      exact U.change w (w.compatibleLegs_join o)
    valid := good
    regular := U.regular hs (K.rigid _) (K.cocone _ o)
    segalAlgebra := L.segal hs.paths
    segalModule := hs.segal.moduleDiagram
    quasi := ff hs.paths (s.pull k.preservesCuts).paths w.paths
      (K.step_fullyFaithful_chord k s.segal)
    preservesMarks := K.preservesMarks k n
    preservesModuleMarks := K.preservesMarksModuleDiagram k n
    fullyFaithful := K.step_fullyFaithful_moduleDiagram k s.segal a
    vertex := K.step_weakEquivalence k s.segal a
  }

end SegalReplacement
end EasternComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open OAI.CategoryTheory.DG Excision.ChamberSquare _root_.CategoryTheory
open Category MonoidalCategory OAI.CategoryTheory.DG.SplitSeam

variable {d : SplitSeam.{0}}

abbrev MatchedPair.smallMatchedPair {p : d.Node} (f : MatchedPair d p) :
    MatchedPair (basepointDiagram p) () :=
  ⟨f.i, f.j, f.pairing, f.x, f.y⟩

variable {p : d.Node}

namespace MatchedPair

variable (f : MatchedPair d p)

abbrev seam (F : DGDiagram d) := f.pair.seam F

abbrev insertWest := westHere f.x f.j

abbrev insertBasepoints := f.markedSeam.atT ≫ f.insertWest

abbrev pairContext := ContextPartition.first (Slot.west f.i p) ctx⟦Slot.east f.j p⟧

variable (F : DGDiagram d)

abbrev insertWestMap := F.act f.insertWest

abbrev pairedMark := F.nullaryValue f.insertBasepoints

lemma obj_marker :
    (f.insertWestMap F).obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker
        (f.pointedSquare F).T) = f.pairedMark F :=
  (F.nullaryObject_comp _ f.markedSeam.atT.underlying f.insertWest.active).symm

lemma insertWestMap_leg (o : d.Closed) :
    f.insertWestMap F ≫ SplitDiagram.leg ((f.seam F).joinCone o) p =
      (f.pointedSquare F).east.right := by
  have h : (f.seam F).act (Seam.close p o) =
      F.act (join p f.pairing) :=
    congrArg F.act (f.pair.close p o)
  rw [SplitDiagram.leg_joinCone, h, insertWestMap, ← SplitDiagram.act_comp]
  rfl

lemma insertWestMap_peel :
    f.insertWestMap F ≫ F.splitPartition f.pairContext =
      Grassmann.alongB (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker (f.pointedSquare F).L)
        (f.pointedSquare F).T.right := by
  have e : f.insertWest = BarGluing.insertOp f.markedSeam.atL ctx⟦Slot.east f.j p⟧ := by
    apply ActiveCat.Hom.ext
    apply SplitSeam.ext_arrow
    exact Fin.cases (by rfl) (Fin.cases (by rfl) (fun i => Fin.elim0 i))
  rw [insertWestMap, e, Grassmann.alongB_eq]
  exact BarGluing.insertOp_split F _ _

lemma restrictContext_here :
    (restrictContext (basepointInclusion p)).map f.smallMatchedPair.insertWest = f.insertWest := by
  apply ActiveCat.Hom.ext
  apply SplitSeam.ext_arrow
  exact Fin.cases (by rfl) (Fin.cases (by rfl) (fun i => Fin.elim0 i))

lemma insertWestMap_natural (K : SegalReplacement p F) :
    f.smallMatchedPair.insertWestMap K.Y ≫ (K.seamComparison f.pair).moduleDiagram.atVertex () =
      (f.comparison K).T.right ≫ f.insertWestMap F :=
  (K.comparisonMap.act_natural f.smallMatchedPair.insertWest).trans
    (congrArg (fun k => (f.comparison K).T.right ≫ F.act k) f.restrictContext_here)

end MatchedPair

private lemma swap {A B : DGCat} (a : A.Obj) :
    Grassmann.alongB a B ≫ (β_ _ _).hom = Grassmann.alongA B a := by
  rw [Grassmann.alongB_eq, Grassmann.alongA_eq, DGCat.leftPt, DGCat.rightPt, assoc,
    BraidedCategory.braiding_naturality]
  rw [leftUnitor_inv_braiding_assoc]

variable {A : AlgebraDiagram d.Node DGCat} {e : d.Node → ℤ}
  {X Y : PointedAction A p} {F : DGDiagram d} {L : PathRepFunctor}

structure MarkedGluing
    (U : CoconeRestrictions L) (f : MatchedPair d p) (F : DGDiagram d)
    (e : d.Node → ℤ) (X Y : PointedAction A p) where
  zero : e p = 0
  closed : d.Closed
  z : (f.pointedSquare F).Z.right.Obj
  m : ((f.seam F).moduleDiagram.atVertex p).Obj
  S : Transposition ((f.seam F).algebraRep L) (f.seam F).moduleDiagram
    (f.pointedSquare F).Z.right e X.moduleDiagram Y.moduleDiagram
  t : S.EquivalenceData
  splits : (S.split.atVertex p).obj m = Y.pairObj X
  joins : (S.cocone.leg p).obj m = z
  cup : S.cocone = U.coaction ((f.seam F).joinCone closed)
  westOppMap : (f.pointedSquare F).L.right ⟶ DGCat.opp.obj X.category
  east : (f.pointedSquare F).T.right ⟶ Y.category
  morita : DGCat.MoritaEquivalence east
  split_formula : S.split.atVertex p =
    F.splitPartition f.pairContext ≫ (westOppMap ⊗ₘ east) ≫ (β_ _ _).hom
  mark : f.pairedMark F = m

namespace MarkedGluing

variable {U : CoconeRestrictions L} {f : MatchedPair d p}
  (s : MarkedGluing U f F e X Y)

def markedPairing : MarkedPairing e X Y :=
  ⟨s.zero, _, s.z, _, _, _, s.m, s.S, s.t, s.splits, s.joins⟩

lemma press_in :
    (f.insertWestMap F).obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker
        (f.pointedSquare F).T) = s.m :=
  (f.obj_marker F).trans s.mark

lemma press_split :
    f.insertWestMap F ≫ s.S.split.atVertex p =
      s.east ≫ Grassmann.alongA Y.category (s.westOppMap.obj
          (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker (f.pointedSquare F).L)) := by
  erw [s.split_formula, ←assoc, f.insertWestMap_peel, ←assoc, Grassmann.alongB_tensor, assoc, swap]

lemma slots :
    (s.east.obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker (f.pointedSquare F).T),
      s.westOppMap.obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker (f.pointedSquare F).L)) = Y.pairObj X :=
  (DGCat.obj_congr s.press_split.symm (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker _)).trans
    ((congrArg (s.S.split.atVertex p).obj s.press_in).trans s.splits)

lemma east_pairObj :
    s.east.obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker (f.pointedSquare F).T) =
      Y.basepoint :=
  congrArg Prod.fst s.slots

lemma mirror_pairObj :
    s.westOppMap.obj (CategoryTheory.BigradedDG.Morita.DGAlgebra.marker (f.pointedSquare F).L) =
      X.basepoint :=
  congrArg Prod.snd s.slots

lemma joint_pairObj :
    CategoryTheory.BigradedDG.Morita.DGAlgebra.marker (f.pointedSquare F).Z = s.z := by
  have h : f.insertWestMap F ≫ s.S.cocone.leg p = (f.pointedSquare F).east.right := by
    rw [s.cup]; exact f.insertWestMap_leg F _
  exact (CategoryTheory.BigradedDG.Morita.DGAlgebra.maps_marker (f.pointedSquare F).east).symm.trans
    ((DGCat.obj_congr h.symm _).trans
    ((congrArg (s.S.cocone.leg p).obj s.press_in).trans s.joins))

def eastMap : (f.pointedSquare F).T ⟶ Y.markedCategory :=
  Excision.ChamberSquare.pointedMap _ _ s.east s.east_pairObj

def gluedMap : (f.pointedSquare F).Z ⟶ s.markedPairing.pointedTarget :=
  Excision.ChamberSquare.pointedMap _ _ (𝟙 _) s.joint_pairObj

lemma entry : MarkedInclusion s.markedPairing _ s.eastMap (f.insertWestMap F) := by
  refine ⟨s.press_in, ?_⟩
  change _ = s.east ≫ Grassmann.alongA _ _
  have q := s.press_split
  rw [s.mirror_pairObj] at q
  exact q

def inducedAction [BarGluing.HasBarGluing] (ready : F.SegalCof) (anchors : Generation F p)
    (ff : ExtendsFullyFaithful L) (K : SegalReplacement p F) (n : K.ConstantOnAlgebra) :
    InducedAction s.markedPairing (f.comparison K) s.eastMap s.gluedMap where
  i := f.insertWestMap F
  markedInclusion := s.entry
  algebraDiagram := _
  algebraRep := _
  moduleDiagram := _
  coaction := _
  b := _
  f := (K.seamComparison f.pair).moduleDiagram
  c := _
  z := (f.comparison K).Z.right
  z_sq := (comp_id _).symm
  restrictionLift := K.restrictionLift f.pair rfl ready anchors n ff U s.closed s.cup s.t.hypotheses
  k := f.smallMatchedPair.insertWestMap K.Y
  k_sq := f.insertWestMap_natural F K
  east_fac := f.smallMatchedPair.insertWestMap_leg K.Y s.closed
  morita := (K.weakEquivalence_comparisonMapE (anchors.east _)).comp s.morita
  bcFactorization := ProjectorLift.compositionFactorization f.restrictedPair s.closed K.segal
    (K.rigid _) (K.cocone _ _) f.restrictedSeam.x K.generatesAlgebra

end MarkedGluing
end EasternComparison

end

end OAI.Geometry.ExoticSphere

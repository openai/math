import OAI.CategoryTheory.DG.SeamModules
import OAI.CategoryTheory.DG.TwoSidedDecomposition

/-!
Splitting at a seam compares the module diagram with its two restrictions. This comparison is
natural and is a weak equivalence for Segal diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

open MonoidalCategory

namespace PathColor

abbrev splitMap {V : Type} {X Y : Diagram V} (f : X ⟶ Y) :=
  ((unpair V).realize X).comp (((plus V).morphism f).tensor ((minus V).morphism f))

end PathColor

variable {d : SplitSeam.{0}} (k : d.Pair) (P : SplitDiagram (TermContext d.Slot) DG.DGCat)

namespace SplitDiagram

abbrev pathRestriction : PathColor.Diagram d.Node :=
  d.pathColor_preservesSlots.toPreservesCuts.pullObj P

/-- A chamber role, of either sign. -/
abbrev part (b : Bool) (i : d.SideIndex b) :
    ModuleDiagram ((PathColor.mode d.Node b).realize P.pathRestriction) :=
  (d.moduleIndex b i).realize P

end SplitDiagram

namespace SplitSeam.Pair

/-- Restriction to a seam. -/
abbrev seam : SplitDiagram (TermContext d.toSeam.Color) DGCat :=
  k.preservesCuts.pullObj P

theorem compareAlgebras_eq : (k.seam P).paths = P.pathRestriction :=
  P.pull_same (s := k.viaSeam_preservesCuts) (t := d.pathColor_preservesSlots.toPreservesCuts)
    k.viaSeam_eq

/-- From the seam chord to direct chords. -/
def compareAlgebras : (k.seam P).paths ⟶ P.pathRestriction :=
  SplitDiagram.identify (k.compareAlgebras_eq P)

theorem isEqToHom_compareAlgebras (x) : IsEqToHom ((k.compareAlgebras P).app x) :=
  SplitDiagram.identify_app _ _

private theorem match_compareAlgebras (x) :
    (k.unpair.realize P).app x = (PathColor.splitMap (k.compareAlgebras P)).app x :=
  (P.split_of_identity (((PathColor.unpair _).into d.pathColor_preservesSlots.toPreservesCuts).cuts
        x)
    (k.isEqToHom _)).trans ((k.compareAlgebras P).split ((PathColor.unpair _).cuts x))

def compareModules :
    ModuleDiagram.Map (PathColor.splitMap (k.compareAlgebras P)) (k.seam P).moduleDiagram
      ((P.part true k.east).tensor (P.part false k.west)) :=
  (k.unfold.realize P).adapt (k.match_compareAlgebras P)

theorem compareModules_app (x) :
    (k.compareModules P).app x = P.split (k.moduleLeg_cuts x) := rfl

theorem compareModules_weak {P} (h : P.Segal) : (k.compareModules P).Weak :=
  fun x => h (k.moduleLeg_cuts x)

end SplitSeam.Pair

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace PathColor.DiagramMap

variable {V W : Type} {j : V → W} {X : PathColor.Diagram V} {Y : PathColor.Diagram W}

def oriented (u : PathColor.DiagramMap j X Y) (b : Bool) :
    AlgebraDiagram.Map j ((mode V b).realize X) ((mode W b).realize Y) where
  app x := u.app ((mode V b).obj x)
  maps := by
    cases b
    · exact u.negative.maps
    · exact u.positive.maps

end PathColor.DiagramMap

variable {d e : SplitSeam.{0}}

namespace SplitSeam.Change

variable (f : d.Change e)

private theorem pathColor_raw {x y : OrderedContext (PathColor d.Node)} (g : x ⟶ y) :
    f.wordMap.rename.raw.map (d.pathColor.map g) =
      e.pathColor.map ((PathColor.change f.node).map g) := by
  apply HasInputs.same
  intro i
  refine ⟨_, ?_, e.hasInputs_pathColor _ _⟩
  rw [PathColor.change_order]
  exact (f.preservesStrings true).words (d.hasInputs_pathColor g i)

theorem pathColor_obj (x : OrderedContext (PathColor d.Node)) :
    f.wordMap.rename.functor.obj (d.pathColor.obj x) =
      e.pathColor.obj ((PathColor.change f.node).obj x) :=
  TermContext.normalize_eq _

theorem pathColor_shift {x y : OrderedContext (PathColor d.Node)} (g : x ⟶ y) :
    f.wordMap.rename.functor.map (d.pathColor.map g) ≫ eqToHom (f.pathColor_obj y) =
      eqToHom (f.pathColor_obj x) ≫ e.pathColor.map ((PathColor.change f.node).map g) := by
  unfold SubstitutionMap.functor
  erw [Functor.comp_map, TermContext.normalization_map, TermContext.fromNormalized_eq,
      TermContext.toNormalized_eq,
    assoc, assoc, eqToHom_trans, eqToHom_refl, comp_id, f.pathColor_raw]

theorem part_obj (b : Bool) (i : d.SideIndex b) (x : VertexString d.Node) :
    f.wordMap.rename.functor.obj ((d.moduleIndex b i).obj x) =
      (e.moduleIndex b (f.sideIndex b i)).obj (x.relabel f.node) :=
  (f.moduleComparison_isEqToHom b i x).choose

end SplitSeam.Change

namespace SplitDiagram

abbrev SeamMap (f : d.Change e) (P : SplitDiagram (TermContext d.Slot) DG.DGCat)
    (Q : SplitDiagram (TermContext e.Slot) DG.DGCat) :=
  P ⟶ f.wordMap.rename.preservesSlots.toPreservesCuts.pullObj Q

namespace SeamMap

variable {f : d.Change e} {P : SplitDiagram (TermContext d.Slot) DG.DGCat}
  {Q : SplitDiagram (TermContext e.Slot) DG.DGCat}
    (u : SeamMap f P Q)

def pathRestriction :
    PathColor.DiagramMap f.node P.pathRestriction Q.pathRestriction where
  app x := u.appAt (f.pathColor_obj x)
  nat eq _ _ := by subst eq; exact u.appAt_natural _ _ _ _ (f.pathColor_shift _)
  unit _ := u.appAt_unit _ _ _
  split ep eq _ _ := by
    subst ep eq
    exact u.appAt_split _ _ _ _ _ (f.pathColor_shift _) (f.pathColor_shift _)

def part (b : Bool) (i : d.SideIndex b) :
    ModuleDiagram.Map (u.pathRestriction.oriented b)
      (P.part b i) (Q.part b (f.sideIndex b i)) where
  app x := u.appAt (f.part_obj b i x)
  maps := {
    nat := fun {x y} g => u.appAt_natural _ _ ((d.moduleIndex b i).active g)
      ((e.moduleIndex b _).active _) (by
        have e := (f.moduleComparison b i).nat g
        rw [(f.moduleComparison_isEqToHom b i x).choose_spec,
          (f.moduleComparison_isEqToHom b i y).choose_spec] at e
        exact e)
    split := fun {x l r} p => u.appAt_split _
      (f.pathColor_obj ((PathColor.mode _ b).obj l)) _
      ((d.moduleIndex b i).cuts p) ((e.moduleIndex b _).cuts _)
      (by
        have e := (f.moduleComparison b i).fst p
        rw [(f.moduleComparison_isEqToHom b i x).choose_spec,
          (f.algebraComparison_isEqToHom b l).choose_spec] at e
        exact e.symm)
      (by
        have e := (f.moduleComparison b i).snd p
        rw [(f.moduleComparison_isEqToHom b i x).choose_spec,
          (f.moduleComparison_isEqToHom b i r).choose_spec] at e
        exact e.symm)
  }

end SeamMap
end SplitDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace SplitDiagram.SeamMap

variable {d e : SplitSeam.{0}}
  {f : d.Change e} {P : SplitDiagram (TermContext d.Slot) DG.DGCat}
    {Q : SplitDiagram (TermContext e.Slot) DG.DGCat}
  (u : SeamMap f P Q)
  (k : d.Pair) (a : e.Closed → e.canJoin (f.west k.west) (f.east k.east))

/-- Passage at a pair gives a seam `BoundaryMap` (includes `moduleDiagram`, `paths`). -/
def boundaryMap : BoundaryMap f.toChange (k.seam P) ((f.pair k a).seam Q) :=
  u.restrictSquare k.preservesCuts (f.pair k a).preservesCuts
    f.toChange.wordMap.rename.preservesSlots.toPreservesCuts
    (f.pairSquare k a)

theorem boundaryMap_appAt {x y} (h : f.toChange.wordMap.rename.functor.obj x = y) :
    (u.boundaryMap k a).appAt h = u.appAt (Hom.square_obj (f.pairSquare k a) h) :=
  u.restrictSquare_appAt k.preservesCuts (f.pair k a).preservesCuts
    f.toChange.wordMap.rename.preservesSlots.toPreservesCuts
    (f.pairSquare k a) h

theorem boundaryMap_paths (x) :
    (u.boundaryMap k a).paths.app x =
      u.appAt (Hom.square_obj (f.pairSquare k a) (f.toChange.pathColor_obj x)) :=
  u.boundaryMap_appAt k a (f.toChange.pathColor_obj x)

theorem boundaryMap_moduleDiagram (x) :
    (u.boundaryMap k a).moduleDiagram.app x =
      u.appAt (Hom.square_obj (f.pairSquare k a) (f.toChange.row_obj x.palindrome)) :=
  u.boundaryMap_appAt k a (f.toChange.row_obj x.palindrome)

theorem compareAlgebras_natural (x) :
    (k.compareAlgebras P).app x ≫ u.pathRestriction.app x =
      (u.boundaryMap k a).paths.app x ≫
        ((f.pair k a).compareAlgebras Q).app ((PathColor.change f.node).obj x) := by
  rw [boundaryMap_paths]
  exact u.appAt_cast (Hom.square_obj (f.pairSquare k a) (f.toChange.pathColor_obj x))
    (f.pathColor_obj x) (k.isEqToHom x).choose ((f.pair k a).isEqToHom ((PathColor.change f.node).obj x)).choose

theorem compareModules_natural (x) :
    (u.boundaryMap k a).moduleDiagram.app x ≫
        ((f.pair k a).compareModules Q).app (x.relabel f.node) =
      (k.compareModules P).app x ≫
        ((u.part true k.east).tensor (u.part false k.west)).app x := by
  rw [boundaryMap_moduleDiagram]
  exact u.appAt_split (Hom.square_obj (f.pairSquare k a) (f.toChange.row_obj x.palindrome))
    (f.part_obj true k.east x) (f.part_obj false k.west x)
    (k.moduleLeg_cuts x) ((f.pair k a).moduleLeg_cuts (x.relabel f.node))
    (f.shift_joint k (f.pair k a) x true
      (Hom.square_obj (f.pairSquare k a) (f.toChange.row_obj x.palindrome)) (f.part_obj true k.east x))
    (f.shift_joint k (f.pair k a) x false
      (Hom.square_obj (f.pairSquare k a) (f.toChange.row_obj x.palindrome)) (f.part_obj false k.west x))

end SplitDiagram.SeamMap

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace SplitSeam.Pair
open Slot

variable {d : SplitSeam.{0}} (k : d.Pair) (P : SplitDiagram (TermContext d.Slot) DG.DGCat)

theorem moduleLeg_east (p : d.Node) :
    k.moduleLeg (VertexString.one p) true =
      (ContextPartition.first (Slot.west k.west p) ctx⟦Slot.east k.east p⟧).snd := by
  apply HasInputs.same
  intro i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
  exact ⟨_, k.moduleLeg_hasInputs .., HasInputs.select ..⟩

theorem moduleLeg_west (p : d.Node) :
    k.moduleLeg (VertexString.one p) false =
      (ContextPartition.first (Slot.west k.west p) ctx⟦Slot.east k.east p⟧).fst := by
  apply HasInputs.same
  intro i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
  exact ⟨_, k.moduleLeg_hasInputs .., HasInputs.select ..⟩

theorem compareModules_vertex (p : d.Node) :
    (k.compareModules P).app (VertexString.one p) =
      P.splitPartition (ContextPartition.first (Slot.west k.west p) ctx⟦Slot.east k.east p⟧) ≫ (β_ _ _).hom := by
  simp only [compareModules_app, moduleLeg_east, moduleLeg_west]
  exact P.flip (ContextPartition.first (Slot.west k.west p) ctx⟦Slot.east k.east p⟧).cuts

end SplitSeam.Pair

namespace SubstitutionMap

variable {C D : Type*} [SubstitutionSystem C] [SubstitutionSystem D]
  {j : C → D} (r : SubstitutionMap j)

private theorem shift_self {x y : TermContext C}
    {u : y.Pos → x.Pos} {h : Function.Injective u}
    {c : ∀ i, x.color (u i) = y.color i}
    {d : ∀ i, (r.functor.obj x).color (u i) = (r.functor.obj y).color i} :
    r.functor.map (x.select y u h c) =
      TermContext.select (r.functor.obj x) (r.functor.obj y) u h d := by
  simpa only [eqToHom_refl, id_comp, comp_id] using!
    (r.select_shift (r.functor.obj x).color (r.functor.obj y).color
      (u := u) (h := h) (c := c) (d := d) rfl rfl)

theorem first_map_fst (a b : C) :
    r.functor.map (ContextPartition.first a ctx⟦b⟧).fst =
      (ContextPartition.first (j a) ctx⟦j b⟧).fst :=
  r.shift_self

theorem first_map_snd (a b : C) :
    r.functor.map (ContextPartition.first a ctx⟦b⟧).snd =
      (ContextPartition.first (j a) ctx⟦j b⟧).snd :=
  r.shift_self

theorem peel_pull (P : SplitDiagram (TermContext D) DG.DGCat) (a b : C) :
    (r.preservesSlots.toPreservesCuts.pullObj P).splitPartition (ContextPartition.first a ctx⟦b⟧) =
      P.splitPartition (ContextPartition.first (j a) ctx⟦j b⟧) := by
  change P.split (r.preservesSlots.cuts (ContextPartition.first a ctx⟦b⟧).cuts) = _
  simp only [first_map_fst, first_map_snd]

end SubstitutionMap

end

end OAI.CategoryTheory.DG

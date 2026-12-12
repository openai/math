import OAI.CategoryTheory.DG.CartesianDerivedMaps
import OAI.CategoryTheory.DG.OrientedStrings
import OAI.CategoryTheory.DG.PathRepresentations
import OAI.CategoryTheory.DG.SeamRelabeling

/-!
Restriction to a seam defines algebra and module diagrams. Their comparison maps act on cyclic bar
rows and commute with closing.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory

variable {s t : Seam.{0}}

namespace Seam.Change

variable (j : s.Change t)

theorem pathColor_raw {x y : OrderedContext (PathColor s.Node)} (f : x ⟶ y) :
    j.wordMap.rename.raw.map ((PathColor.seam s).map f) =
      (PathColor.seam t).map ((PathColor.change j.node).map f) :=
  WordGrammar.hom_ext fun i => funext fun ⟨⟩ => by
    change ((((PathColor.seam s).map f).term i).word ()).map j.wordMap.letter = _
    rw [PathColor.seam_word, PathColor.seam_word, PathColor.change_order]
    exact List.map_map

theorem pathColor_obj (x : OrderedContext (PathColor s.Node)) :
    j.wordMap.rename.functor.obj ((PathColor.seam s).obj x) =
      (PathColor.seam t).obj ((PathColor.change j.node).obj x) :=
  TermContext.normalize_eq _

theorem pathColor_shift {x y : OrderedContext (PathColor s.Node)} (f : x ⟶ y) :
    j.wordMap.rename.functor.map ((PathColor.seam s).map f) ≫ eqToHom (j.pathColor_obj y) =
      eqToHom (j.pathColor_obj x) ≫ (PathColor.seam t).map ((PathColor.change j.node).map f) := by
  unfold SubstitutionMap.functor
  erw [Functor.comp_map, TermContext.normalization_map, TermContext.fromNormalized_eq,
      TermContext.toNormalized_eq,
    assoc, assoc, eqToHom_trans, eqToHom_refl, comp_id, j.pathColor_raw]

end Seam.Change
namespace SplitDiagram

variable (X : SplitDiagram (TermContext s.Color) DG.DGCat)

abbrev paths : PathColor.Diagram s.Node :=
  (PathColor.seam_preservesSlots s).toPreservesCuts.pullObj X

theorem SegalCof.paths {X : SplitDiagram (TermContext s.Color) DG.DGCat} (h : X.SegalCof) :
    X.paths.SegalCof := h.pull _

abbrev algebraRep (K : PathRepFunctor) : AlgebraRep ((PathColor.double s.Node).realize X.paths) :=
  K.make X.paths

abbrev moduleDiagram : ModuleDiagram ((PathColor.double s.Node).realize X.paths) :=
  s.palindrome.realize X

theorem Segal.moduleDiagram {X : SplitDiagram (TermContext s.Color) DG.DGCat} (h : X.Segal) :
    X.moduleDiagram.Segal := fun _ _ _ p => h (s.palindrome.cuts p)

abbrev BoundaryMap (j : s.Change t) (X : SplitDiagram (TermContext s.Color) DG.DGCat)
    (Y : SplitDiagram (TermContext t.Color) DG.DGCat) :=
  X ⟶ j.wordMap.rename.preservesSlots.toPreservesCuts.pullObj Y

variable {j : s.Change t} {X : SplitDiagram (TermContext s.Color) DG.DGCat}
  {Y : SplitDiagram (TermContext t.Color) DG.DGCat}

def BoundaryMap.paths (f : BoundaryMap j X Y) :
    PathColor.DiagramMap j.node X.paths Y.paths where
  app x := f.appAt (j.pathColor_obj x)
  nat e a b := by
    subst e
    exact f.appAt_natural _ _ _ _ (j.pathColor_shift _)
  unit _ := f.appAt_unit _ _ _
  split ep eq c d := by
    subst ep eq
    exact f.appAt_split _ _ _ _ _ (j.pathColor_shift _) (j.pathColor_shift _)

abbrev BoundaryMap.algebraRep (f : BoundaryMap j X Y) (K : PathRepFunctor) :
    AlgebraRep.Map f.paths.doubled (X.algebraRep K) (Y.algebraRep K) :=
  K.map f.paths

end SplitDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open VertexString

/-- Projection renamed and normalized, compared on equal-length contexts. -/
theorem SubstitutionMap.select_shift {C D : Type*} [SubstitutionSystem C] [SubstitutionSystem D]
    {p : C → D} (r : SubstitutionMap p) {x y : TermContext C} (a : x.Pos → D) (b : y.Pos → D)
    {u : y.Pos → x.Pos} {h : Function.Injective u}
    {c : ∀ i, x.color (u i) = y.color i} {d : ∀ i, a (u i) = b i}
    (ea : r.functor.obj x = ⟨x.len, a⟩) (eb : r.functor.obj y = ⟨y.len, b⟩) :
    r.functor.map (x.select y u h c) ≫ eqToHom eb =
      eqToHom ea ≫ TermContext.select ⟨x.len, a⟩ ⟨y.len, b⟩ u h d := by
  have A : x.post p = ⟨x.len, a⟩ := (x.post p).normalize_eq.symm.trans ea
  have B : y.post p = ⟨y.len, b⟩ := (y.post p).normalize_eq.symm.trans eb
  cases eq_of_heq (TermContext.mk.inj A).2
  cases eq_of_heq (TermContext.mk.inj B).2
  unfold SubstitutionMap.functor
  erw [Functor.comp_map, TermContext.normalization_map, TermContext.fromNormalized_eq,
      TermContext.toNormalized_eq, assoc, assoc, eqToHom_trans,
    eqToHom_refl, comp_id, r.map_select]

variable {s t : Seam.{0}} {l m : VertexString s.Node}

namespace Seam.Change

variable (j : s.Change t)

theorem row_obj (l : VertexString s.Node) :
    j.wordMap.rename.functor.obj l.barContext = (l.relabel j.node).barContext :=
  j.barComparison_end _

theorem row_shift (f : l ⟶ m) :
    j.wordMap.rename.functor.map (barMap f).underlying ≫ eqToHom (j.row_obj m) =
    eqToHom (j.row_obj l) ≫ (barMap (j.relabelStrings.map f)).underlying := by
  have h := j.barComparison_barMap f
  rw [barComparison_eq, barComparison_eq] at h
  exact h

theorem toEdges_shift (f : GapEmbedding l m) :
    j.wordMap.rename.functor.map f.toEdges ≫
      eqToHom (j.pathColor_obj ((PathColor.edgeContext _).obj m)) =
    eqToHom (j.row_obj l) ≫ (f.relabel j.node).toEdges := by
  apply SubstitutionMap.select_shift

theorem toBar_shift (f : GapEmbedding l m)
    (e : GapEmbedding.Ends l m) (d : GapEmbedding.Ends (l.relabel j.node) (m.relabel j.node)) :
    j.wordMap.rename.functor.map (f.toBar e) ≫ eqToHom (j.row_obj m) =
    eqToHom (j.row_obj l) ≫ (f.relabel j.node).toBar d := by
  apply SubstitutionMap.select_shift

end Seam.Change

namespace SplitDiagram.BoundaryMap

variable {j : s.Change t} {X : SplitDiagram (TermContext s.Color) DG.DGCat}
  {Y : SplitDiagram (TermContext t.Color) DG.DGCat}
variable (f : BoundaryMap j X Y)

def barApp (l : VertexString s.Node) : X.barDiagram.obj l ⟶ Y.barDiagram.obj (l.relabel j.node) :=
  f.appAt (j.row_obj l)

theorem barApp_natural (g : l ⟶ m) :
    X.barDiagram.map g ≫ f.barApp m = f.barApp l ≫ Y.barDiagram.map (j.relabelStrings.map g) :=
  f.appAt_natural _ _ (barMap g).active (barMap _).active (j.row_shift g)

def moduleDiagram : ModuleDiagram.Map f.paths.doubled X.moduleDiagram Y.moduleDiagram where
  app x := f.barApp x.palindrome
  maps := {
    nat g := f.barApp_natural (palindromeMap g)
    split p := f.appAt_split _ _ _ (s.palindrome.cuts p) (t.palindrome.cuts (p.relabel j.node))
      (j.toEdges_shift p.palindromeFst) (j.toBar_shift p.palindromeSnd p.palindromeEnds (p.relabel j.node).palindromeEnds)
  }

variable {z z' : DG.DGCat} (c : X.barDiagram ⟶ (const _).obj z)
  (c' : Y.barDiagram ⟶ (const _).obj z')
         (u : z ⟶ z')

/-- Vertex legs suffice to check preservation of closing. -/
def CompatibleLegs : Prop :=
  ∀ p, leg c p ≫ u = f.app _ ≫ leg c' (j.node p)

variable {f c c' u} in
theorem CompatibleLegs.all (h : f.CompatibleLegs c c' u) (l : VertexString s.Node) :
    c.app l ≫ u = f.barApp l ≫ c'.app (l.relabel j.node) := by
  have a : c.app l = X.barDiagram.map (l.vertex 0) ≫ leg c l.initial :=
    ((c.naturality (l.vertex 0)).trans (comp_id _)).symm
  have b : c'.app (l.relabel j.node) =
      Y.barDiagram.map (j.relabelStrings.map (l.vertex 0)) ≫ leg c' (j.node l.initial) :=
    ((c'.naturality (j.relabelStrings.map (l.vertex 0))).trans (comp_id _)).symm
  erw [a, assoc, h, b, ← assoc, ← assoc, ← barApp_natural]
  rfl

end SplitDiagram.BoundaryMap

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Seam

variable {s t : Seam.{0}}

theorem Seam.Change.tracks_close (j : s.Change t)
    (p : s.Node) (h : s.Closed) :
    j.wordMap.rename.preservesSlots.activeCat.map (Seam.close p h) =
      Seam.close (j.node p) (j.closed h) := by
  apply ActiveCat.Hom.ext
  apply WordGrammar.hom_ext
  intro i
  cases i using Fin.cases with
  | zero => funext e; cases e; rfl
  | succ i => exact Fin.elim0 i

theorem SplitDiagram.BoundaryMap.compatibleLegs_join
    {j : s.Change t} {X : SplitDiagram (TermContext s.Color) DG.DGCat}
      {Y : SplitDiagram (TermContext t.Color) DG.DGCat}
    (f : BoundaryMap j X Y) (h : s.Closed) :
    f.CompatibleLegs (X.joinCone h) (Y.joinCone (j.closed h)) (f.app ctx⟦Color.join h⟧) := by
  intro p
  rw [leg_joinCone, leg_joinCone]
  exact (f.natural (Seam.close p h).active).trans
    (congrArg (f.app _ ≫ ·) (congrArg Y.act (j.tracks_close p h)))

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory

namespace VertexString.GapEmbedding

variable {V : Type}

def empty (l : VertexString V) (q : V) : GapEmbedding l (one q) :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

variable {s : Seam.{0}} {l m : VertexString s.Node} {q : s.Node}

theorem cuts_edges_end (e : Ends l (one q)) :
    Cuts (refl l).toEdges ((empty l q).toBar e) := by
  apply barContext_cuts
  ext i
  constructor
  · rintro ⟨j, _⟩
    exact Fin.elim0 j
  · exact fun h => False.elim (h ⟨i, rfl⟩)

theorem barMap_toEdges (f : l ⟶ m) :
    (barMap f).underlying ≫ (refl m).toEdges =
    (refl l).toEdges ≫ (PathColor.edgeContext _ ⋙ PathColor.seam s).map f :=
  toEdges_nat _ _ _ _ fun _ => (List.map_id ..).symm

theorem barMap_toEnd (f : ActiveMap false l m)
    (e : Ends l (one q)) (e' : Ends m (one q)) :
    (barMap f.hom).underlying ≫ (empty m q).toBar e' =
    (empty l q).toBar e ≫ 𝟙 _ := by
  have h : (barMap (𝟙 (one q))).underlying = 𝟙 _ :=
    congrArg ActiveCat.Hom.underlying ((cyclicBar s).map_id _)
  rw [← h]
  refine toBar_nat _ _ _ _ _ _ ⟨fun i => Fin.elim0 i, ?_, ?_⟩
  · rw [f.first,id_apply,steps_self,steps_self]; rfl
  · rw [f.final, id_apply, steps_self, steps_self]; rfl

end VertexString.GapEmbedding

open VertexString
namespace SplitDiagram

theorem cuts_arg {I C : Type*} [Category* I] [HasProjections I] [Category* C]
    [MonoidalCategory C] [SymmetricCategory C] (X : SplitDiagram I C)
    {x l r : I} {p p' : x ⟶ l} {d d' : x ⟶ r} {c : Cuts p d} {c' : Cuts p' d'}
    (e : p = p') (f : d = d') :
    X.split c = X.split c' := by subst e f; rfl

variable {s : Seam.{0}} (X : SplitDiagram (TermContext s.Color) DG.DGCat)
  {l m : VertexString s.Node} {q : s.Node}

def splitLast (e : GapEmbedding.Ends l (one q)) :
    X.barDiagram.obj l ⟶ X.obj (GapEmbedding.edgeContext l) ⊗ X.barDiagram.obj (one q) :=
  X.split (GapEmbedding.cuts_edges_end e)

theorem splitLast_natural (f : VertexString.ActiveMap false l m)
    (e : GapEmbedding.Ends l (one q)) (e' : GapEmbedding.Ends m (one q)) :
    X.barDiagram.map f.hom ≫ X.splitLast e' =
    X.splitLast e ≫ (((PathColor.plus s.Node).realize X.paths).map f ⊗ₘ 𝟙 _) := by
  refine (X.natural (GapEmbedding.cuts_edges_end e) (GapEmbedding.cuts_edges_end e')
      (barMap f.hom).active
    ((PathColor.seam_preservesSlots s).active ((PathColor.plus s.Node).active f)) (Active.id _)
    (GapEmbedding.barMap_toEdges _) (GapEmbedding.barMap_toEnd f _ _)).trans ?_
  rw [X.map_id]
  rfl

theorem moduleDiagram_finish (x : VertexString s.Node) :
    X.moduleDiagram.split (.finish x) =
      X.splitLast (CutAt.finish x).palindromeEnds :=
  let p := CutAt.finish x
  have a : p.palindromeFst = GapEmbedding.refl _ := GapEmbedding.ext fun _ => rfl
  have b : p.palindromeSnd = GapEmbedding.empty _ x.finalColor :=
    GapEmbedding.ext fun i => Fin.elim0 i
  X.cuts_arg (c := s.palindrome.cuts p) (c' := GapEmbedding.cuts_edges_end p.palindromeEnds)
    (congrArg GapEmbedding.toEdges a) (congrArg (fun h => GapEmbedding.toBar h p.palindromeEnds) b)

open PathColor.SingleEdge
variable (a : PathColor.SingleEdge s.Node)

abbrev insertUnit (q : s.Node) := X.barDiagram.map (PathColor.SingleEdge.unit q).hom

/-- Pair negative with positive. -/
abbrev mergeAt := X.barDiagram.map a.pair.hom

abbrev loopSplit (q : s.Node) := X.splitLast (l := loop q) (q := q) ⟨rfl, rfl⟩

abbrev collapseAt := X.moduleDiagram.map (.toInitial a.vertexString)

theorem mergeAt_split :
    X.mergeAt a ≫ X.loopSplit a.tgt =
      X.moduleDiagram.split (.finish a.vertexString) ≫
        ((a.pointedTarget X.paths).arrow ⊗ₘ 𝟙 _) := by
  rw [moduleDiagram_finish]
  exact X.splitLast_natural a.pair (CutAt.finish a.vertexString).palindromeEnds ⟨rfl, rfl⟩

abbrev unitAt {V : Type} (Y : PathColor.Diagram V) (q : V) :=
  (Y.unit ((PathColor.plus V).blank q)).inv ≫
    ((PathColor.plus V).realize Y).map (PathColor.SingleEdge.unit q)

theorem splitLast_one (q : s.Node) :
    X.splitLast (l := one q) (q := q) ⟨rfl, rfl⟩ =
    (λ_ _).inv ≫ (X.paths.unit ((PathColor.plus _).blank q)).inv ▷ _ := by
  let i := X.paths.unit ((PathColor.plus _).blank q)
  change _ = (λ_ _).inv ≫ i.inv ▷ _
  refine (cancel_mono (i.hom ▷ _)).mp ?_
  rw [assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, comp_id]
  erw [← X.moduleDiagram_finish (one q)]
  exact X.moduleDiagram.law.start (one q)

theorem insertUnit_split (q : s.Node) :
    X.insertUnit q ≫ X.loopSplit q =
      (λ_ _).inv ≫ unitAt X.paths q ▷ _ := by
  refine (X.splitLast_natural (PathColor.SingleEdge.unit q) (q := q) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).trans ?_
  rw [splitLast_one]
  unfold unitAt
  erw [comp_whiskerRight, assoc, tensorHom_def, MonoidalCategory.whiskerLeft_id, comp_id]

variable {X} {z : DG.DGCat} (t : X.barDiagram ⟶ (const _).obj z)

theorem insertUnit_cocone (q : s.Node) :
    X.insertUnit q ≫ t.app (loop q) = leg t q :=
  (t.naturality _).trans (comp_id _)

theorem mergeAt_cocone :
    X.mergeAt a ≫ t.app (loop a.tgt) =
      X.collapseAt a ≫ leg t a.src :=
  (t.naturality _).trans (t.naturality (palindromeMap (.toInitial a.vertexString))).symm

end SplitDiagram

end

end OAI.CategoryTheory.DG

/-! ## The edge formula -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory

namespace SplitDiagram

open VertexString PathColor.SingleEdge GrassmannH

variable {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat}
    {a : PathColor.SingleEdge s.Node} {x : (a.pointedTarget X.paths).src.Obj}
    {u : (X.moduleDiagram.atVertex a.tgt).Obj} {v : (X.moduleDiagram.atVertex a.src).Obj}
    {Z : DG.DGCat} (c : X.barDiagram ⟶ (const _).obj Z)
    (b : X.moduleDiagram.ActionInput a.vertexString x u v)
      (w : (a.pointedTarget X.paths).PointedHom x)

/-- Candidate entry in the loop row. -/
abbrev LoopHom :=
  GrassmannHomH (X.barDiagram.obj (loop a.tgt))
    ((X.insertUnit a.tgt).obj u) ((X.mergeAt a).obj b.entry)

def InLoopImage (ν : GrassmannHomH Z ((leg c a.tgt).obj u) ((leg c a.src).obj v)) : Prop :=
  ∃ g : LoopHom b,
    HEq (via (X.loopSplit a.tgt) g) (GrassmannH.pair w (ident (X.moduleDiagram.atVertex a.tgt) u)) ∧
    HEq (via (c.app (loop a.tgt)) g) ν

theorem insertUnit_loopSplit (a : PathColor.SingleEdge s.Node)
    (u : (X.moduleDiagram.atVertex a.tgt).Obj) :
    (X.loopSplit a.tgt).obj ((X.insertUnit a.tgt).obj u) = ((a.pointedTarget X.paths).basepoint,
        u) :=
  DGCat.obj_congr (X.insertUnit_split a.tgt) u

theorem mergeAt_loopSplit :
    (X.loopSplit a.tgt).obj ((X.mergeAt a).obj b.entry) =
      ((a.pointedTarget X.paths).arrow.obj x, u) :=
  (DGCat.obj_congr (X.mergeAt_split a) b.entry).trans
    (congrArg ((a.pointedTarget X.paths).arrow ⊗ₘ 𝟙 _).obj b.split)

theorem insertUnit_obj (q : s.Node) (u : (X.moduleDiagram.atVertex q).Obj) :
    (c.app (loop q)).obj ((X.insertUnit q).obj u) = (leg c q).obj u :=
  DGCat.obj_congr (insertUnit_cocone c q) u

theorem mergeAt_obj :
    (c.app (loop a.tgt)).obj ((X.mergeAt a).obj b.entry) = (leg c a.src).obj v :=
  (DGCat.obj_congr (mergeAt_cocone a c) b.entry).trans (congrArg (leg c a.src).obj b.actEdge)

end SplitDiagram

end

end OAI.CategoryTheory.DG

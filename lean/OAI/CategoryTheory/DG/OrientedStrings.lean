import OAI.CategoryTheory.DG.DoubledStrings
import OAI.CategoryTheory.DG.SlotBundles

/-!
Signed edge strings give the algebra indexing of a split seam and the two orientations of a cyclic
bar string.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace Seam

open VertexString

variable (s : Seam.{0})

abbrev double : AlgebraDiagram.Indexing s.Node (TermContext s.Color) :=
  (PathColor.double _).into (PathColor.seam_preservesSlots s).toPreservesCuts

def palindrome : ModuleDiagram.Indexing s.double where
  obj x := x.palindrome.barContext
  map f := (barMap (palindromeMap f)).underlying
  active f := (barMap (palindromeMap f)).active
  map_id x := by
    rw [palindromeMap_id]
    exact congrArg ActiveCat.Hom.underlying ((cyclicBar s).map_id x.palindrome)
  map_comp f g := by
    rw [palindromeMap_comp]
    exact congrArg ActiveCat.Hom.underlying ((cyclicBar s).map_comp (palindromeMap f)
        (palindromeMap g))
  fst p := p.palindromeFst.toEdges
  snd p := p.palindromeSnd.toBar p.palindromeEnds
  cuts p := GapEmbedding.barContext_cuts _ _ (p.path false).split _
  nat e := ⟨GapEmbedding.toEdges_nat _ _ _ _ e.palindromeFst,
    GapEmbedding.toBar_nat _ _ _ _ _ _ e.palindromeSnd⟩

  coassoc p q r t := by
    obtain ⟨a, b, c⟩ := PathColor.palindrome_assoc p q r t
    refine ⟨(GapEmbedding.toEdges_project ..).trans (congrArg GapEmbedding.toEdges a),
      (GapEmbedding.toEdges_project ..).trans ((congrArg GapEmbedding.toEdges b).trans
        (GapEmbedding.toBar_toEdges _ r.palindromeEnds _).symm), ?_⟩
    rw [GapEmbedding.toBar_toBar, c]
  start x := by
    have e : (CutAt.start x).palindromeSnd = GapEmbedding.refl _ :=
      ((CutAt.start x).path false).outer_start
    rw [e, GapEmbedding.toBar_refl]

variable {s} {x y : VertexString s.Node}

/-- Gap word, positive half. -/
theorem palindrome_posGap (f : VertexString.ActiveMap true x y) (i : y.Gap) :
    ((s.palindrome.map f).term (y.posGap i).castSucc).word (y.palindrome.gapEdge _) =
      (steps (f i.castSucc) (f i.succ)).map (fun j => x.palindrome.gapLetter (x.posGap j)) := by
  refine (barContext_barMap_gap (palindromeMap f) _).trans ?_
  rw [posGap_start, posGap_end, palindromeMap_posIndex, palindromeMap_posIndex, posGap_steps]
  exact List.map_map

/-- Gap word, negative half. -/
theorem palindrome_negGap (f : VertexString.ActiveMap true x y) (i : y.Gap) :
    ((s.palindrome.map f).term (y.negGap i).castSucc).word (y.palindrome.gapEdge _) =
      ((steps (f i.rev.castSucc) (f i.rev.succ)).reverse.map Fin.rev).map
        (fun j => x.palindrome.gapLetter (x.negGap j)) := by
  refine (barContext_barMap_gap (palindromeMap f) _).trans ?_
  rw [negGap_start, negGap_end, palindromeMap_negIndex, palindromeMap_negIndex, negGap_steps]
  exact List.map_map

/-- Word for chamber slot. -/
theorem palindrome_end (f : VertexString.ActiveMap true x y) (b : Bool) :
    ((s.palindrome.map f).term y.palindrome.top).word (y.palindrome.endEdge b) =
      if b then
        (steps (f y.top) x.top).map (fun j => x.palindrome.gapLetter (x.posGap j)) ++
          [x.palindrome.endLetter true]
      else
        x.palindrome.endLetter false ::
          ((steps (f y.top) x.top).reverse.map Fin.rev).map
            (fun j => x.palindrome.gapLetter (x.negGap j)) := by
  refine (barContext_barMap_top (palindromeMap f) b).trans ?_
  rw [← y.posIndex_top, ← y.negIndex_top, ← x.posIndex_top, ← x.negIndex_top,
    palindromeMap_posIndex, palindromeMap_negIndex, posGap_steps, negGap_steps]
  simp only [List.map_map, Function.comp_def]

end Seam

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace SplitSeam

variable {d : SplitSeam.{0}}
variable {x y z : TermContext d.Slot}

/-- Word at output slot j has indexed letters (without constants). -/
def HasInputs (f : x ⟶ y) (j : y.Pos) (l : List x.Pos) : Prop :=
  (f.term j).word () = l.map fun i => .var i ()

namespace HasInputs

variable {f : x ⟶ y} {j : y.Pos} {l : List x.Pos}

theorem id (x : TermContext d.Slot) (i) :
    HasInputs (𝟙 x) i [i] := rfl

theorem same {g : x ⟶ y}
    (h : ∀ j : y.Pos, ∃ l, HasInputs f j l ∧ HasInputs g j l) : f = g := by
  apply ext_arrow; intro j
  obtain ⟨l, a, b⟩ := h j
  exact Eq.trans a (Eq.symm b)

private theorem asVar (i : x.Pos) (c : d.Slot) (hc : x.color i = c) :
    (x.asVar i c hc).word () = [.var i ()] := by
  subst c
  rfl

theorem select {s : y.Pos → x.Pos} (hs hc) (j) :
    HasInputs (x.select y s hs hc) j [s j] :=
  asVar _ _ _

theorem wire (h : HasInputs f j l) (i : x.Pos) :
    slotMap f i = some j ↔ i ∈ l := by
  rw [TermContext.slotMap_some_iff]
  refine ((f.term j).support_iff i ()).trans ?_
  constructor
  · rintro ⟨⟨⟩, t, hh⟩
    rw [h, List.mem_map] at hh
    obtain ⟨k, hk, e⟩ := hh
    cases e; exact hk
  · exact fun hi => ⟨(), 1, h.symm ▸ List.mem_map_of_mem hi⟩

private theorem expandVar (f : x ⟶ y) (i : y.Pos) :
    expandOne (Expr.write f.term) (.var i ()) = (f.term i).word () := by
  change ((f.term i).word ()).map _ = _
  exact List.map_id _

theorem chain {g : y ⟶ z} {k : z.Pos} {α : Type}
    {m : List α} {s : α → y.Pos} (h : HasInputs g k (m.map s))
    {u : α → List x.Pos} (t : ∀ i, HasInputs f (s i) (u i)) :
    HasInputs (f ≫ g) k (m.flatMap u) := by
  change expand (Expr.write f.term) ((g.term k).word ()) = _
  rw [h, expand, List.flatMap_map, List.flatMap_map, List.map_flatMap]
  simp only [expandVar, show ∀ i, _ = _ from t]

theorem final {g : y ⟶ z} {k : z.Pos}
    (h : HasInputs g k [j]) (t : HasInputs f j l) :
    HasInputs (f ≫ g) k l := by
  change expand (Expr.write f.term) ((g.term k).word ()) = _
  rw [h, expand, List.map_singleton, List.flatMap_singleton, expandVar, t]

theorem initial {g : y ⟶ z} {k : z.Pos} {α : Type}
    {m : List α} {s : α → y.Pos} (h : HasInputs g k (m.map s))
    {u : α → x.Pos} (t : ∀ i, HasInputs f (s i) [u i]) :
    HasInputs (f ≫ g) k (m.map u) := by
  have e (n : List α) : n.flatMap (fun i => [u i]) = n.map u := by
    induction n <;> simp [*]
  rw [← e]
  exact h.chain t

end HasInputs

/-- Projection criterion by words at slots. -/
theorem proj_of_hasInputs {f : x ⟶ y} (r : y.Pos → x.Pos)
    (hr : StrictMono r)
    (h : ∀ j, HasInputs f j [r j]) : Projects f := by
  have hc (j) : x.color (r j) = y.color j := by
    have q := ((f.term j).spans ()).runs
    rw [h] at q
    exact Slot.endpoints_injective (DirectedEdge.ext q.1.symm q.2)
  have hf : f = x.select y r hr.injective hc :=
    HasInputs.same fun j => ⟨_, h j, HasInputs.select ..⟩
  rw [hf]
  exact TermContext.projects_select r hr hc

namespace ModuleStrings

universe u

def flipList {α : Type u} (b : Bool) (l : List α) :=
  cond b l l.reverse

def flipArc {V : Type} (b : Bool) (a : DirectedEdge V) :=
  cond b a ⟨a.dst, a.src⟩

/-- A frame comparing a `SplitSeam` context with chords (over the extended set of vertices that
includes anchors). Slots possibly permuted. -/
structure Frame (b : Bool) (x : TermContext d.Slot) (X : TermContext (PathColor d.Vertex)) where
  atPos : X.Pos ≃ x.Pos
  vertex (i : X.Pos) :
    (x.color (atPos i)).endpoints = flipArc b (PathColor.arc (X.color i))

open InputOrder

variable {X Y Z : TermContext (PathColor d.Vertex)} {b : Bool}
  {p : Frame b x X} {q : Frame b y Y}
  {f : x ⟶ y} {g : y ⟶ z} {F : X ⟶ Y} {G : Y ⟶ Z}

/-- The words match under the comparison of slots. -/
def PreservesOrder (p : Frame b x X) (q : Frame b y Y) (f : x ⟶ y) (F : X ⟶ Y) :=
  ∀ i, HasInputs f (q.atPos i) ((flipList b (order (F.term i))).map p.atPos)

namespace PreservesOrder

theorem id (p : Frame b x X) : PreservesOrder p p (𝟙 _) (𝟙 _) := by
  intro i
  rw [TermContext.term_id, order_var]
  cases b <;> exact HasInputs.id ..

theorem comp (h : PreservesOrder p q f F) {r : Frame b z Z} (k : PreservesOrder q r g G) :
    PreservesOrder p r (f ≫ g) (F ≫ G) := by
  intro i
  rw [TermContext.term_comp, order_sub]
  cases b <;>
    simpa only [flipList, Bool.cond_false, Bool.cond_true, List.reverse_flatMap, List.map_flatMap,
      Function.comp_def] using (k i).chain h

theorem ext (h : PreservesOrder p q f F) {f' : x ⟶ y} {F'}
    (h' : PreservesOrder p q f' F') (e : F = F') : f = f' := by
  subst F'
  apply HasInputs.same
  intro j
  obtain ⟨i, rfl⟩ := q.atPos.surjective j
  exact ⟨_, h i, h' i⟩

theorem wire (h : PreservesOrder p q f F) (i j) :
    slotMap f (p.atPos i) = some (q.atPos j) ↔ slotMap F i = some j := by
  rw [(h j).wire, List.mem_map, TermContext.slotMap_some_iff, ← mem_order]
  simp only [Equiv.apply_eq_iff_eq, exists_eq_right]
  cases b
  · exact List.mem_reverse
  · rfl

theorem live (h : PreservesOrder p q f F) (i) :
    p.atPos i ∈ DG.live f ↔ i ∈ DG.live F := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨k, rfl⟩ := q.atPos.surjective j
    exact ⟨k, (h.wire _ _).mp hj⟩
  · exact fun ⟨_, hj⟩ => ⟨_, (h.wire _ _).mpr hj⟩

theorem active (h : PreservesOrder p q f F) (a : Active F) : Active f := by
  intro i
  obtain ⟨j, rfl⟩ := p.atPos.surjective i
  exact (h.live j).mpr (a j)

theorem cuts (h : PreservesOrder p q f F) {g : x ⟶ z} {G}
    {r : Frame b z Z} (k : PreservesOrder p r g G) (a : Cuts F G) (u : Projects f)
      (v : Projects g) :
    Cuts f g := by
  refine ⟨u, v, Set.ext fun i => ?_⟩
  obtain ⟨j, rfl⟩ := p.atPos.surjective i
  rw [Set.mem_compl_iff, h.live, k.live, a.compl]
  rfl

end PreservesOrder

private theorem runs (p : Frame b x X) {a : DirectedEdge d.Vertex} {l : List X.Pos}
    (h : Runs (PathColor.arc ∘ X.color) a l) :
    Runs (Slot.endpoints ∘ x.color) (flipArc b a) ((flipList b l).map p.atPos) := by
  cases b
  · induction l generalizing a with
    | nil => exact Eq.symm h
    | cons i l ih =>
      have e := p.vertex i
      unfold flipArc flipList
      rw [Bool.cond_false, Bool.cond_false, List.reverse_cons, List.map_append, List.map_singleton]

      refine (ih h.2).append ?_
      exact ⟨(congrArg DirectedEdge.src e).symm, (congrArg DirectedEdge.dst e).trans h.1.symm⟩
  · exact (Runs.map_iff (form := Slot.endpoints ∘ x.color) (profile := PathColor.arc ∘
          X.color) p.atPos p.vertex _ _).mpr h

private theorem sum_edge (c : d.Slot) (f : Edge c → ℤ) :
    ∑ e, f e = f () := Fintype.sum_unique (ι := Unit) _

private def splitSeamTerm {c : d.Slot} (l : List x.Pos) (hd : l.Nodup)
    (h : Runs (Slot.endpoints ∘ x.color) c.endpoints l) : Term x c where
  support := l.toFinset
  word _ := l.map fun i => .var i ()
  spans _ := spans_of <| (Runs.map_iff _ (fun _ => rfl) _ _).mpr h
  linear w _ := by
    simp only [sum_edge]
    clear h
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi, hd⟩ := List.nodup_cons.mp hd
      rw [List.map_cons, weight_cons, ih hd, List.toFinset_cons,
        Finset.sum_insert (by simpa using hi)]

variable (p q)

private def inputList (F : X ⟶ Y) (j : y.Pos) : List x.Pos :=
  (flipList b (order (F.term (q.atPos.symm j)))).map p.atPos

private theorem mem_inputList (F : X ⟶ Y) (i : X.Pos) (j : y.Pos) :
    p.atPos i ∈ inputList p q F j ↔ i ∈ used (F.term (q.atPos.symm j)) := by
  simp only [inputList, List.mem_map, Equiv.apply_eq_iff_eq, exists_eq_right]
  cases b
  · exact List.mem_reverse.trans (mem_order _ _)
  · exact mem_order _ _

def Frame.lift (F : X ⟶ Y) : x ⟶ y where
  term j := splitSeamTerm (inputList p q F j)
    (by
      refine List.Nodup.map p.atPos.injective ?_
      cases b
      · exact List.nodup_reverse.mpr (nodup _)
      · exact nodup _)
    (by
      obtain ⟨k, rfl⟩ := q.atPos.surjective j
      rw [q.vertex, inputList, Equiv.symm_apply_apply]
      exact runs p (PathColor.runs _))
  apart := by
    intro i j a
    obtain ⟨k, rfl⟩ := p.atPos.surjective a
    change p.atPos k ∈ (inputList p q F i).toFinset → p.atPos k ∈ (inputList p q F j).toFinset → _
    simp only [List.mem_toFinset, mem_inputList]
    intro hi hj
    exact q.atPos.symm.injective (F.apart hi hj)

theorem Frame.preservesOrder (F : X ⟶ Y) : PreservesOrder p q (p.lift q F) F := by
  intro j
  change (inputList p q F (q.atPos j)).map _ = _
  rw [inputList, Equiv.symm_apply_apply]

end ModuleStrings
end SplitSeam

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace AlgebraDiagram.Indexing
universe v u

variable {V : Type} {J : Type u} [Category.{v} J] [HasProjections J]

def alignObj (A : AlgebraDiagram.Indexing V J)
    (X : VertexString V → J) (e : A.obj = X) :
    AlgebraDiagram.Indexing V J where
  obj := X
  map f := e ▸ (A.map f)
  active := by subst e; exact A.active
  map_id := by subst e; exact A.map_id
  map_comp := by subst e; exact A.map_comp
  blank := by subst e; exact A.blank
  fst p := e ▸ (A.fst p)
  snd p := e ▸ (A.snd p)
  cuts := by subst e; exact A.cuts
  nat := by subst e; exact A.nat
  coassoc := by subst e; exact A.coassoc
  start := by subst e; exact A.start
  finish := by subst e; exact A.finish

end AlgebraDiagram.Indexing

namespace VertexString

def orientGap (b : Bool) {n : ℕ} : Fin n ≃ Fin n :=
  cond b (.refl _) Fin.revPerm

theorem orientGap_orientGap (b : Bool) {n : ℕ} (i : Fin n) :
    orientGap b (orientGap b i) = i := by
  cases b
  · exact Fin.rev_rev _
  · rfl

variable {n : ℕ}

/-- Vertex positions of the chord in a slot. -/
def sourcePos (b : Bool) (i : Fin n) : Fin (n+1) :=
  cond b (orientGap b i).castSucc (orientGap b i).succ

def targetPos (b : Bool) (i : Fin n) : Fin (n+1) :=
  cond b (orientGap b i).succ (orientGap b i).castSucc

end VertexString

namespace PathColor
open InputOrder SplitSeam.ModuleStrings

variable {V : Type} {x y l r : VertexString V}

abbrev modes (b : Bool) (x : VertexString V) : OrderedContext (PathColor V) :=
  ⟨⟨x.n, fun i => of (x.color (sourcePos b i)) (x.color (targetPos b i))⟩, trivial⟩

def mode (V : Type) (b : Bool) : AlgebraDiagram.Indexing V (OrderedContext (PathColor V)) :=
  (side V b).alignObj (modes b) (by cases b <;> rfl)

theorem mode_order (b : Bool) (f : VertexString.ActiveMap false x y) (i : y.Gap) :
    order (((mode V b).map f).hom.term (orientGap b i)) =
      (flipList b (steps (f i.castSucc) (f i.succ))).map (orientGap b) := by
  cases b
  · refine (minus_order f i.rev).trans ?_
    rw [Fin.rev_rev]
    rfl
  · exact (plus_order f i).trans (List.map_id _).symm

theorem mode_fst (b : Bool) (p : CutAt x l r) (i : l.Gap) :
    order (((mode V b).fst p).hom.term (orientGap b i)) = [orientGap b (p.gapFst i)] := by
  cases b
  · refine (minus_fst p i.rev).trans ?_
    rw [← p.backFst_eq, Fin.rev_rev]
    rfl
  · exact plus_fst p i

theorem mode_snd (b : Bool) (p : CutAt x l r) (i : r.Gap) :
    order (((mode V b).snd p).hom.term (orientGap b i)) = [orientGap b (p.gapSnd i)] := by
  cases b
  · refine (minus_snd p i.rev).trans ?_
    rw [← p.backSnd_eq, Fin.rev_rev]
    rfl
  · exact plus_snd p i

end PathColor

namespace SplitSeam
open InputOrder ModuleStrings

variable (d : SplitSeam.{0})

def pathColorSlot (c : PathColor d.Node) : d.Slot :=
  .arrow c.src c.dst

def pathColorWordMap : WordMap d.pathColorSlot where
  vertex := Vertex.node
  key k := Empty.elim k.name
  edge _ := Equiv.refl _
  key_path k := Empty.elim k.name
  edge_arc _ _ := rfl
  preservesCharge _ := funext (fun k => Empty.elim k.name)
  edgeLabelsMap := EdgeLabels.erase _ _

abbrev pathColor : OrderedContext (PathColor d.Node) ⥤ TermContext d.Slot :=
  PathColor.forget _ ⋙ d.pathColorWordMap.rename.raw

theorem pathColor_preservesSlots : PreservesSlots d.pathColor :=
  (PathColor.forget_preservesSlots _).comp d.pathColorWordMap.rename.preservesSlots_raw

theorem hasInputs_pathColor {a b : OrderedContext (PathColor d.Node)} (f : a ⟶ b) (j) :
    HasInputs (d.pathColor.map f) j (order (x := a.obj) (f.hom.term j)) := by
  change ((f.hom.term j).word ()).map d.pathColorWordMap.letter = _
  rw [PathColor.word_order]
  exact List.map_map

def algebraIndex (b : Bool) : AlgebraDiagram.Indexing d.Node (TermContext d.Slot) :=
  (PathColor.mode _ b).into d.pathColor_preservesSlots.toPreservesCuts

variable {d} {x y l r : VertexString d.Node}

theorem algebraIndex_map (b : Bool) (f : VertexString.ActiveMap false x y) (i : y.Gap) :
    HasInputs ((d.algebraIndex b).map f) (orientGap b i)
      ((flipList b (steps (f i.castSucc) (f i.succ))).map (orientGap b)) := by
  erw [← PathColor.mode_order]
  exact d.hasInputs_pathColor ..

theorem algebraIndex_fst (b : Bool) (p : CutAt x l r) (i : l.Gap) :
    HasInputs ((d.algebraIndex b).fst p) (orientGap b i) [orientGap b (p.gapFst i)] := by
  erw [← PathColor.mode_fst]
  exact d.hasInputs_pathColor ..

theorem algebraIndex_snd (b : Bool) (p : CutAt x l r) (i : r.Gap) :
    HasInputs ((d.algebraIndex b).snd p) (orientGap b i) [orientGap b (p.gapSnd i)] := by
  erw [← PathColor.mode_snd]
  exact d.hasInputs_pathColor ..

namespace ModuleStrings

/-- Shadow model on chords (positive, over the extended vertices). -/
abbrev pathIndex (d : SplitSeam.{0}) :=
  (PathColor.plus d.Vertex).into (PathColor.forget_preservesSlots _).toPreservesCuts

def arrowFrame (b : Bool) (x : VertexString d.Node) :
    Frame b ((d.algebraIndex b).obj x) ((pathIndex d).obj (x.relabel Vertex.node)) where
  atPos := orientGap b
  vertex i := by
    change (⟨.node (x.color (sourcePos b (orientGap b i))),
            .node (x.color (targetPos b (orientGap b i)))⟩ : DirectedEdge d.Vertex) = _
    rw [sourcePos, targetPos, orientGap_orientGap]
    cases b <;> rfl

theorem arrowFrame_map (b : Bool) (f : VertexString.ActiveMap false x y) :
    PreservesOrder (arrowFrame b x) (arrowFrame b y)
      ((d.algebraIndex b).map f) ((pathIndex d).map (f.relabel Vertex.node)) := by
  intro i
  change HasInputs _ _ ((flipList b
    (order (((PathColor.plus d.Vertex).map (f.relabel Vertex.node)).hom.term i))).map _)
  rw [PathColor.plus_order]
  exact algebraIndex_map b f i

theorem flipList_one {α : Type} (b : Bool) (a : α) :
    flipList b [a] = [a] := by cases b <;> rfl

theorem arrowFrame_fst (b : Bool) (p : CutAt x l r) :
    PreservesOrder (arrowFrame b x) (arrowFrame b l)
      ((d.algebraIndex b).fst p) ((pathIndex d).fst (p.relabel Vertex.node)) := by
  intro i
  change HasInputs _ _ ((flipList b
    (order (((PathColor.plus d.Vertex).fst (p.relabel Vertex.node)).hom.term i))).map _)
  rw [PathColor.plus_fst, flipList_one, List.map_singleton]
  exact algebraIndex_fst b p i

theorem arrowFrame_snd (b : Bool) (p : CutAt x l r) :
    PreservesOrder (arrowFrame b x) (arrowFrame b r)
      ((d.algebraIndex b).snd p) ((pathIndex d).snd (p.relabel Vertex.node)) := by
  intro i
  change HasInputs _ _ ((flipList b
    (order (((PathColor.plus d.Vertex).snd (p.relabel Vertex.node)).hom.term i))).map _)
  rw [PathColor.plus_snd, flipList_one, List.map_singleton]
  exact algebraIndex_snd b p i

end ModuleStrings
end SplitSeam

end

end OAI.CategoryTheory.DG

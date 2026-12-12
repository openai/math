import OAI.CategoryTheory.DG.DiagramIndexing
import OAI.CategoryTheory.DG.OrderedContexts

/-!
Paths of variables form the unmarked seam grammar and retain the order of their input edges.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

def unmarkedSeam (V : Type) : Seam where
  Node := V
  Mark _ _ := Empty

abbrev PathColor (V : Type) := (unmarkedSeam V).ArrowColor

namespace PathColor

variable {V W : Type} {x y : TermContext (PathColor V)} {c : PathColor V}
open SubstitutionSystem WordGrammar

/-- Chord attached to vertices. -/
abbrev of (p q : V) : PathColor V := ⟨p, q⟩

abbrev arc (c : PathColor V) : DirectedEdge V := ⟨c.src, c.dst⟩

abbrev varLetter (i : x.Pos) : Letter x := .var i ()

@[elab_as_elim] def letterCases {motive : Letter x → Sort*}
    (a : Letter x) (variableLetter : ∀ i, motive (varLetter i)) : motive a := by
  rcases a with ⟨(⟨i,e⟩|k),l⟩
  · exact variableLetter i
  · exact Empty.elim k.name

def index (a : Letter x) : x.Pos :=
  letterCases a (fun i => i)

private def inputList (t : Term x c) : List x.Pos := (t.word ()).map index

private theorem member (t : Term x c) (i : x.Pos) : i ∈ inputList t ↔ i ∈ used t := by
  rw [inputList, List.mem_map]
  refine Iff.trans ?_ (t.support_iff i ()).symm
  constructor
  · rintro ⟨a, h, rfl⟩
    induction a using letterCases
    exact ⟨(), 1, h⟩
  · rintro ⟨_, _, h⟩; exact ⟨_, h, rfl⟩

private theorem distinct (t : Term x c) : (inputList t).Nodup := by
  have hinj : Function.Injective (index (x := x)) := by
    intro a b
    induction a using letterCases
    induction b using letterCases
    exact congrArg varLetter
  refine List.Nodup.map hinj (List.nodup_iff_injective_get.mpr ?_)
  intro i j e
  let o : t.Occ := ⟨(), i⟩
  let p : t.Occ := ⟨(), j⟩
  have hi : (t.letter o).sym = .var (index (t.letter o)) () :=
    letterCases (motive := fun a => a.sym = .var (index a) ()) _ (fun _ => rfl)
  have e' : (t.letter p).sym = (t.letter o).sym := congrArg Letter.sym e.symm
  have he := (t.unique_occ _ (t.support_of_occ _ _ _ hi) ()).unique hi (e'.trans hi)
  exact Fin.ext (congrArg (fun q => q.2.val) he)

private theorem flatten (t : Term x c) (f : ∀ i, Term y (x.color i)) (h) :
    inputList (sub t f h) = (inputList t).flatMap (fun i => inputList (f i)) := by
  change (expand (Expr.write f) (t.word ())).map index = _
  simp only [inputList, expand, List.map_flatMap, List.flatMap_map]
  congr 1
  funext a
  induction a using letterCases with
  | variableLetter i =>
    change (((f i).word ()).map (Letter.inside 1)).map _ = _
    exact List.map_map

instance : InputOrder (PathColor V) where
  order := inputList
  mem_order := member
  nodup := distinct
  order_sub := flatten

open InputOrder

theorem word_order (t : Term x c) :
    t.word () = (order t).map varLetter := by
  change _ = ((t.word ()).map index).map _
  rw [List.map_map, show (varLetter ∘ index : Letter x → _) = id from
    funext (by intro a; induction a using letterCases; rfl), List.map_id]

theorem order_injective : Function.Injective (order (x := x) (c := c)) := by
  intro t u e
  exact Expr.ext_word (by funext k; cases k; rw [word_order t, word_order u, e])

theorem runs (t : Term x c) :
    Runs (arc ∘ x.color) c.arc (order t) := by
  apply (Runs.map_iff (form := Letter.profile (x := x)) varLetter (fun _ => rfl) _ _).mp
  rw [← word_order]
  exact (t.spans ()).runs

private theorem weight_letters (w : Symbol x → ℤ) (l : List x.Pos) (hd : l.Nodup) :
    weight w (l.map varLetter) = ∑ i ∈ l.toFinset, w (.var i ()) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, weight_cons, ih hd, List.toFinset_cons, Finset.sum_insert
        (by simpa using ha)]

private theorem sum_edge (c : PathColor V) (f : Edge c → ℤ) :
    ∑ e, f e = f () := Fintype.sum_unique (ι := Unit) _

def ofPath (l : List x.Pos) (hd : l.Nodup) (hw : Runs (arc ∘ x.color) c.arc l) :
    Term x c where
  support := l.toFinset
  word _ := l.map varLetter
  spans _ := {
    runs := (Runs.map_iff _ (fun _ => rfl) _ _).mpr hw
    fits := fun _ _ => trivial
    order := List.pairwise_of_forall (fun _ _ => trivial)
  }
  linear w _ := by simpa only [sum_edge] using (weight_letters w l hd)

theorem order_ofPath (l : List x.Pos) (hd) (hw : Runs (arc ∘ x.color) c.arc l) :
    order (ofPath l hd hw) = l :=
  List.map_map.trans (List.map_id _)

abbrev forget (V : Type) : OrderedContext (PathColor V) ⥤ TermContext (PathColor V) :=
  (orderedSubcategory _).forget

theorem forget_preservesSlots (V : Type) : PreservesSlots (forget V) :=
  (orderedSubcategory _).strictOnSlots.preservesSlots

section

abbrev changeColor (j : V → W) (c : PathColor V) : PathColor W :=
  of (j c.src) (j c.dst)

def changeWordMap (j : V → W) : WordMap (changeColor j) where
  vertex := j
  key k := Empty.elim k.name
  edge _ := Equiv.refl _
  key_path k := Empty.elim k.name
  edge_arc _ _ := rfl
  preservesCharge _ := funext (fun k => Empty.elim k.name)
  edgeLabelsMap := EdgeLabels.erase _ _

abbrev rename (j : V → W) := (changeWordMap j).rename

theorem keeps (j : V → W) : (rename j).PreservesOrder := by
  intro x c t
  change ((t.word ()).map (changeWordMap j).letter).map index =
    (t.word ()).map index
  rw [List.map_map]
  congr 1
  funext a
  induction a using letterCases
  rfl

def change (j : V → W) : OrderedContext (PathColor V) ⥤ OrderedContext (PathColor W) :=
  (SubstitutionMap.PreservesOrder.maps (keeps j)).on

theorem change_trim (j : V → W) : StrictOnSlots (change j) :=
  (SubstitutionMap.PreservesOrder.maps (keeps j)).strictOnSlots (rename j).strictOnSlots

theorem change_order (j : V → W) {a b : OrderedContext (PathColor V)} (f : a ⟶ b) (i) :
    order (((change j).map f).hom.term i) = order (f.hom.term i) :=
  keeps j _

end

section
variable (s : Seam.{0})

abbrev seamColor (c : PathColor s.Node) : s.Color := .arrow c.src c.dst

def seamWordMap : WordMap (seamColor s) where
  vertex := @Seam.BoundaryVertex.node s
  key k := Empty.elim k.name
  edge _ := Equiv.refl _
  key_path k := Empty.elim k.name
  edge_arc _ _ := rfl
  preservesCharge _ := funext (fun k => Empty.elim k.name)
  edgeLabelsMap := EdgeLabels.erase _ _

def seam : OrderedContext (PathColor s.Node) ⥤ TermContext s.Color :=
  forget _ ⋙ (seamWordMap s).rename.raw

theorem seam_preservesSlots : PreservesSlots (seam s) :=
  (forget_preservesSlots _).comp (seamWordMap s).rename.preservesSlots_raw

theorem seam_word {a b : OrderedContext (PathColor s.Node)} (f : a ⟶ b) (i) :
    (((seam s).map f).term i).word () =
      (order (f.hom.term i)).map (fun j => .var j ()) := by
  change ((f.hom.term i).word ()).map (seamWordMap s).letter = _
  rw [word_order]
  exact List.map_map

end

abbrev rev (c : PathColor V) : PathColor V := of c.dst c.src

private theorem runs_reverse (l : List x.Pos) (h : Runs (arc ∘ x.color) c.arc l) :
    Runs (arc ∘ (x.post rev).color) c.rev.arc l.reverse := by
  induction l generalizing c with
  | nil => exact Eq.symm h
  | cons i l ih =>
    rw [List.reverse_cons]
    exact (ih (c := of _ _) h.2).append ⟨rfl, h.1.symm⟩

def revTerm (t : Term x c) : Term (x.post rev) c.rev :=
  ofPath _ (List.nodup_reverse.mpr (nodup t)) (runs_reverse _ (runs t))

theorem order_revTerm (t : Term x c) : order (revTerm t) = (order t).reverse :=
  order_ofPath ..

def reverseRename (V : Type) : SubstitutionMap (rev (V := V)) where
  term := revTerm
  support t := Set.ext fun i => by rw [← mem_order,order_revTerm,List.mem_reverse,mem_order]
  variable_eq _ i := order_injective (by rw [order_revTerm, order_var, order_var];rfl)
  substitution _ _ _ _ := order_injective (by
    rw [order_revTerm, order_sub, order_sub, List.reverse_flatMap]
    simp only [order_revTerm, Function.comp_def])

theorem reverses : (reverseRename V).Reverses := fun t => order_revTerm t

def reverse (V : Type) : OrderedContext (PathColor V) ⥤ OrderedContext (PathColor V) :=
  (SubstitutionMap.Reverses.maps _ reverses).on

theorem reverse_preservesSlots (V : Type) : PreservesSlots (reverse V) := by
  have t := (reverseRename V).preservesSlots_raw.comp TermContext.mirror_preservesSlots
  obtain ⟨e, h⟩ := t.slots
  refine PreservesSlots.ofSlotMapAndProjects _ (fun x => e x.obj) (fun f => h f.hom)
    (fun hp => t.projects hp)

theorem order_reverse {a b : OrderedContext (PathColor V)} (f : a ⟶ b) (i) :
    order (((reverse V).map f).hom.term i) =
      (order (f.hom.term i.rev)).reverse.map Fin.rev := by
  refine (TermContext.mirror_order ((reverseRename V).raw.map f.hom) i).trans ?_
  change (order (revTerm _)).map _ = _
  rw [order_revTerm]

end PathColor

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace PathColor

open InputOrder SubstitutionSystem VertexString

variable {V W : Type} {x y z : VertexString V}

abbrev gaps (x : VertexString V) : OrderedContext (PathColor V) :=
  ⟨⟨x.n, fun i => of (x.color i.castSucc) (x.color i.succ)⟩, trivial⟩

namespace EdgeContext

theorem walks (x : VertexString V) (i j : x.Pos) (h : i ≤ j) :
    WordGrammar.Runs (arc ∘ (gaps x).obj.color) ⟨x.color i, x.color j⟩ (steps i j) := by
  induction j, h using between i with
  | base => rw [steps_self]; exact rfl
  | step k h ih =>
    rw [← append_steps h k.castSucc_lt_succ.le, steps_one]
    exact ih.append ⟨rfl, rfl⟩

def term (f : x ⟶ y) (i : y.Gap) :
    Term (gaps x).obj ((gaps y).obj.color i) :=
  PathColor.ofPath (steps (f i.castSucc) (f i.succ)) (steps_nodup ..) (by
    simpa only [f.preservesColor] using walks x _ _ (f.mono i.castSucc_lt_succ.le))

theorem trace (f : x ⟶ y) (i : y.Gap) :
    order (term f i) = steps (f i.castSucc) (f i.succ) :=
  order_ofPath ..

theorem across (f : x ⟶ y) {i j : y.Gap} (h : i < j) :
    ∀ a ∈ used (term f i), ∀ b ∈ used (term f j), a < b := by
  simp only [← mem_order, trace, mem_steps]
  intro a ha b hb
  exact Nat.lt_of_lt_of_le ha.2 (Nat.le_trans (f.mono (show i.succ ≤ j.castSucc from h)) hb.1)

def map (f : x ⟶ y) : gaps x ⟶ gaps y where
  hom := ⟨term f, by
    intro i j a hi hj
    rcases lt_trichotomy i j with h|h|h
    · exact (lt_irrefl a (across f h a hi a hj)).elim
    · exact h
    · exact (lt_irrefl a (across f h a hj a hi)).elim⟩
  permit := ⟨fun i => show (order (term f i)).Pairwise _ by
      rw [trace]; exact steps_sorted .., across f⟩

end EdgeContext

theorem hom_ext {a b : OrderedContext (PathColor V)} {f g : a ⟶ b}
    (h : ∀ i, order (f.hom.term i) = order (g.hom.term i)) :
    f = g :=
  ProjectionSubcategory.Mor.ext (TermContext.hom_ext (fun i => order_injective (h i)))

def edgeContext (V : Type) : VertexString V ⥤ OrderedContext (PathColor V) where
  obj := gaps
  map := EdgeContext.map
  map_id x := PathColor.hom_ext fun i => by
    change order (EdgeContext.term _ i) = order (var _ i)
    rw [EdgeContext.trace, id_apply, id_apply, steps_one, order_var]
  map_comp f g := PathColor.hom_ext fun i => by
    change order (EdgeContext.term _ i) = order (sub (EdgeContext.term g i) (EdgeContext.term f) _)
    simp only [order_sub, EdgeContext.trace]
    exact (flatMap_steps f f.mono (g.mono i.castSucc_lt_succ.le)).symm

theorem order_edgeContext (f : x ⟶ y) (i : y.Gap) :
    order (((edgeContext V).map f).hom.term i) = steps (f i.castSucc) (f i.succ) :=
  EdgeContext.trace ..

theorem live_edgeContext (f : x ⟶ y) (a : x.Gap) :
    a ∈ live ((edgeContext V).map f) ↔ (f 0).val ≤ a.val ∧ a.val < (f y.top).val := by
  rw [← mem_steps, ← flatMap_steps f f.mono (Fin.zero_le y.top), List.mem_flatMap]
  refine exists_congr fun i => ?_
  rw [mem_steps, and_iff_right (show (0 : y.Pos).val ≤ i.val ∧ i.val < y.top.val from
    ⟨Nat.zero_le _, i.isLt⟩)]
  change slotMap ((edgeContext V).map f).hom a = _ ↔ _
  rw [TermContext.slotMap_some_iff, ← mem_order, order_edgeContext]

theorem active_edgeContext (f : x ⟶ y) (first : f 0 = 0) (last : f y.top = x.top) :
    Active ((edgeContext V).map f) := by
  intro a
  change x.Gap at a
  refine (live_edgeContext f a).mpr ?_
  rw [first,last]
  exact ⟨Nat.zero_le _, a.isLt⟩

theorem projects_edgeContext (f : x ⟶ y)
    (h : ∀ i : y.Gap, (f i.succ).val = (f i.castSucc).val + 1) :
    Projects ((edgeContext V).map f) := by
  let r (i : y.Gap) : x.Gap := ⟨(f i.castSucc).val, by have := h i; omega⟩
  have strict : StrictMono r := by
    intro i j hij
    change (f i.castSucc).val + 1 ≤ (f j.castSucc).val
    rw [← h]
    exact f.mono (show i.succ ≤ j.castSucc from hij)
  have next (i) : (r i).succ = f i.succ := Fin.ext (h i).symm

  have colors (i) : (gaps x).obj.color (r i) = (gaps y).obj.color i := by
    change of (x.color (f i.castSucc)) (x.color (r i).succ) = of (y.color _) (y.color _)
    rw [next, f.preservesColor, f.preservesColor]
  have e : ((edgeContext V).map f).hom =
      (gaps x).obj.select (gaps y).obj r strict.injective colors :=
    TermContext.hom_ext fun i => order_injective (by
      change _ = order ((gaps x).obj.asVar (r i) _ _)
      rw [order_edgeContext, order_asVar, ← next]
      exact steps_one (r i))
  change Projects ((edgeContext V).map f).hom
  rw [e]
  exact TermContext.projects_select _ strict colors

theorem cuts_edgeContext (p : VertexString.CutAt x y z) :
    Cuts ((edgeContext V).map p.fst) ((edgeContext V).map p.snd) := by
  refine ⟨projects_edgeContext _ (fun _ => rfl), projects_edgeContext _ (fun _ => rfl), ?_⟩
  ext a
  rw [Set.mem_compl_iff, live_edgeContext, live_edgeContext, p.snd_top]
  change x.Gap at a
  change y.n ≤ a.val ∧ a.val < x.n ↔ ¬(0 ≤ a.val ∧ a.val < y.n)
  omega

def plus (V : Type) : AlgebraDiagram.Indexing V (OrderedContext (PathColor V)) where
  obj := (edgeContext V).obj
  map f := (edgeContext V).map f.hom
  active f := active_edgeContext _ f.first f.final
  map_id _ := (edgeContext V).map_id _
  map_comp _ _ := (edgeContext V).map_comp ..
  blank _ := ⟨fun i => Fin.elim0 i⟩
  fst p := (edgeContext V).map p.fst
  snd p := (edgeContext V).map p.snd
  cuts := cuts_edgeContext
  nat e := by simp only [← map_comp,e.left,e.right,and_self]
  coassoc := by
    intro x ab a b c bc p q r s
    simp only [← map_comp]
    refine ⟨rfl, rfl, congrArg (edgeContext V).map (VertexString.hom_ext fun i => Fin.ext ?_)⟩
    change a.n+(b.n+i.val) = ab.n+i.val
    rw [q.size, Nat.add_assoc]
  start _ := Eq.trans
    (congrArg (edgeContext V).map (VertexString.hom_ext (g := 𝟙 _) fun i => Fin.ext (Nat.zero_add _)))
    ((edgeContext V).map_id _)
  finish _ := (edgeContext V).map_id _

def minus (V : Type) : AlgebraDiagram.Indexing V (OrderedContext (PathColor V)) :=
  (plus V).into (reverse_preservesSlots V).toPreservesCuts

def side (V : Type) : Bool → AlgebraDiagram.Indexing V (OrderedContext (PathColor V))
  | true => plus V
  | false => minus V

end PathColor

abbrev VertexString.relabelHom {V W : Type} {x y : VertexString V} (j : V → W) (f : x ⟶ y) :
    x.relabel j ⟶ y.relabel j :=
  ⟨f, f.mono, fun i => congrArg j (f.preservesColor i)⟩

namespace PathColor

variable {V W : Type} {x y : VertexString V}

theorem change_edgeContext (j : V → W) (f : x ⟶ y) :
    (change j).map ((edgeContext V).map f) = (edgeContext W).map (VertexString.relabelHom j f) :=
  hom_ext fun i => by rw [change_order,order_edgeContext,order_edgeContext]

theorem change_reverse (j : V → W) {a b : OrderedContext (PathColor V)} (f : a ⟶ b) :
    (change j).map ((reverse V).map f) = (reverse W).map ((change j).map f) :=
  hom_ext fun i => by rw [change_order,order_reverse,order_reverse,change_order]

theorem change_edgeContext_minus (j : V → W) (f : x ⟶ y) :
    (change j).map ((reverse V).map ((edgeContext V).map f)) =
      (reverse W).map ((edgeContext W).map (VertexString.relabelHom j f)) := by
  rw [change_reverse, change_edgeContext]

end PathColor

end

end OAI.CategoryTheory.DG

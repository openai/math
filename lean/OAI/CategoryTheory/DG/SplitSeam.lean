import OAI.CategoryTheory.DG.SeamTerms

/-!
The two sides of a split seam carry opposite actions. Path reversal exchanges them.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe u u'

structure SplitSeam extends Seam.{u} where
  West : Type u
  East : Type u
  WestMark : West → Node → Type u
  EastMark : East → Node → Type u
  canJoin : West → East → Prop

namespace SplitSeam

inductive Slot (d : SplitSeam.{u})
  | arrow (p q : d.Node)
  | west (i : d.West) (q : d.Node)
  | east (j : d.East) (p : d.Node)
  | join (i : d.West) (j : d.East) (h : d.canJoin i j)

inductive Vertex (d : SplitSeam.{u})
  | node (p : d.Node)
  | left (i : d.West)
  | right (j : d.East)

variable {d : SplitSeam.{u}}

def Slot.endpoints : d.Slot → DirectedEdge d.Vertex
  | .arrow p q => ⟨.node p, .node q⟩
  | .west i q => ⟨.left i, .node q⟩
  | .east j p => ⟨.node p, .right j⟩
  | .join i j _ => ⟨.left i, .right j⟩

theorem Slot.endpoints_injective : Function.Injective (@endpoints d) := by
  rintro (_|_|_|_) (_|_|_|_) h <;> cases h <;> rfl

open Slot WordGrammar

inductive Key (d : SplitSeam.{u})
  | act {p q : d.Node} (k : d.Mark p q)
  | west {i : d.West} {q : d.Node} (k : d.WestMark i q)
  | east {j : d.East} {p : d.Node} (k : d.EastMark j p)

def Key.slot : d.Key → d.Slot
  | @Key.act _ p q _ => Slot.arrow p q
  | @Key.west _ i q _ => Slot.west i q
  | @Key.east _ j p _ => Slot.east j p

instance : WordGrammar d.Slot where
  Vertex := d.Vertex
  Key := d.Key
  Edge _ := Unit
  arc {c} _ := c.endpoints
  path k := k.slot.endpoints

instance (c : d.Slot) : Unique (Edge c) := inferInstanceAs (Unique Unit)

instance : Unique (Label d.Slot) := inferInstanceAs (Unique Unit)

def slot {x : TermContext d.Slot} : Symbol x → d.Slot
  | .var i _ => x.color i
  | .key k => k.slot

theorem profile_symbol {x : TermContext d.Slot} (s : Symbol x) :
    s.profile = (slot s).endpoints := by cases s <;> rfl

variable {e : SplitSeam.{u'}}

/-- Map including pieces. -/
structure Change (d : SplitSeam.{u}) (e : SplitSeam.{u'}) extends d.toSeam.Change e.toSeam where
  west : d.West → e.West
  east : d.East → e.East
  westMark {i q} : d.WestMark i q → e.WestMark (west i) (node q)
  eastMark {j p} : d.EastMark j p → e.EastMark (east j) (node p)
  map_canJoin {i j} : d.canJoin i j → e.canJoin (west i) (east j)

namespace Change

variable (f : d.Change e)

def vertex : d.Vertex → e.Vertex
  | .node p => .node (f.node p)
  | .left i => .left (f.west i)
  | .right j => .right (f.east j)

def slot : d.Slot → e.Slot
  | .arrow p q => .arrow (f.node p) (f.node q)
  | .west i q => .west (f.west i) (f.node q)
  | .east j p => .east (f.east j) (f.node p)
  | .join i j h => .join (f.west i) (f.east j) (f.map_canJoin h)

def key : d.Key → e.Key
  | .act k => .act (f.mark k)
  | .west k => .west (f.westMark k)
  | .east k => .east (f.eastMark k)

def wordMap : WordMap f.slot where
  vertex := f.vertex
  key := f.key
  edge _ := Equiv.refl _
  key_path k := by cases k <;> rfl
  edge_arc c _ := by cases c <;> rfl
  preservesCharge {w} hw := by
    change w = 0 at hw
    subst w
    exact rfl
  edgeLabelsMap := EdgeLabels.erase _ _

end Change

def arrowSlot (d : SplitSeam.{u}) (a : d.toSeam.ArrowColor) : d.Slot := arrow a.src a.dst

def arrowWordMap (d : SplitSeam.{u}) : WordMap d.arrowSlot where
  vertex := Vertex.node
  key k := Key.act k.name
  edge _ := Equiv.refl _
  key_path _ := rfl
  edge_arc _ _ := rfl
  preservesCharge {w} hw := by
    change w = 0 at hw
    subst w
    exact rfl
  edgeLabelsMap := EdgeLabels.erase _ _

end SplitSeam

/-! ## Words -/

open WordGrammar SplitSeam SplitSeam.Slot
namespace SplitSeam

variable {d : SplitSeam.{u}} {x y : TermContext d.Slot} {c b : d.Slot}

/-- One edge, so extensionality by words. -/
theorem ext_term {t s : SubstitutionSystem.Term x c}
    (h : t.word () = s.word ()) : t = s :=
  WordGrammar.Expr.ext_word (by funext e; cases e; exact h)

theorem ext_arrow {f g : x ⟶ y}
    (h : ∀ i, (f.term i).word () = (g.term i).word ()) : f = g :=
  TermContext.hom_ext (fun i => ext_term (h i))

theorem spans_of {a : DirectedEdge d.Vertex} {l : Word x}
    (h : Runs Letter.profile a l) : Spans a l where
  runs := h
  fits _ _ := trivial
  order := List.pairwise_of_forall (fun _ _ => trivial)

def wordVars : Word x → Multiset x.Pos :=
  List.sum ∘ List.map fun
    | ⟨.var i _, _⟩ => {i}
    | ⟨.key _, _⟩ => 0

def ofPath (l : Word x) (h : Runs Letter.profile c.endpoints l) : WordTerm x c where
  vars := wordVars l
  word _ := l
  spans _ := spans_of h
  linear w hw := by
    change (fun k => w (.key k)) = 0 at hw
    simp only [Fintype.sum_unique]
    clear h
    induction l with
    | nil => simp [wordVars]
    | cons z l ih =>
      rcases z with ⟨(⟨i,_⟩|k),_⟩
      · simp [wordVars, ih]
        rfl
      · simp [wordVars, ih, show w (.key k) = 0 from congrFun hw k]

end SplitSeam

namespace WordTerm

variable {d : SplitSeam.{u}} {x y : TermContext d.Slot} {a b c : d.Slot}

def identityEdge (x : TermContext d.Slot) (p : d.Node) : WordTerm x (arrow p p) :=
  SplitSeam.ofPath [] rfl

def splitSeamKey (x : TermContext d.Slot) (k : d.Key) : WordTerm x k.slot :=
  SplitSeam.ofPath [.key k] ⟨rfl, rfl⟩

def concat (m : WordTerm x a) (n : WordTerm x b) (c : d.Slot)
    (h₁ : a.endpoints.dst = b.endpoints.src)
    (h₂ : c.endpoints = ⟨a.endpoints.src, b.endpoints.dst⟩) : WordTerm x c where
  vars := m.vars + n.vars
  word _ := m.word () ++ n.word ()
  spans _ := by
    apply SplitSeam.spans_of
    change Runs _ c.endpoints _
    rw [h₂]
    apply (m.spans ()).runs.append (q := a.endpoints.dst)
    rw [h₁]
    exact (n.spans ()).runs
  linear w hw := by
    rw [Multiset.map_add, Multiset.sum_add, ← m.linear w hw, ← n.linear w hw]
    simp only [Fintype.sum_unique, weight_append]
    rfl

variable {p q r : d.Node} {i : d.West} {j : d.East}

abbrev composeEdges (m : WordTerm x (arrow p q)) (n : WordTerm x (arrow q r)) :
    WordTerm x (arrow p r) :=
  concat m n _ rfl rfl

abbrev actWest (m : WordTerm x (west i q)) (n : WordTerm x (arrow q r)) :
    WordTerm x (west i r) :=
  concat m n _ rfl rfl

abbrev actEast (m : WordTerm x (arrow p q)) (n : WordTerm x (east j q)) :
    WordTerm x (east j p) :=
  concat m n _ rfl rfl

abbrev join (m : WordTerm x (west i q)) (n : WordTerm x (east j q))
    (h : d.canJoin i j) : WordTerm x (Slot.join i j h) :=
  concat m n _ rfl rfl

end WordTerm

namespace SplitSeam

variable {d : SplitSeam.{u}}

def entry (p : d.Node) :
    ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk ctx⟦arrow p p⟧ :=
  contextHom⟦_,_ | .identityEdge _ _⟧

def insertKey (k : d.Key) :
    ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk ctx⟦k.slot⟧ :=
  contextHom⟦_,_ | .splitSeamKey _ k⟧

def composeArrows (p q r : d.Node) :
    ActiveCat.mk ctx⟦arrow p q, arrow q r⟧ ⟶ ActiveCat.mk ctx⟦arrow p r⟧ :=
  contextHom⟦_,_ | .composeEdges (.var _ 0) (.var _ 1)⟧

/-- `ArrowColor` first, even on right action. -/
def actWest (i : d.West) (p q : d.Node) :
    ActiveCat.mk ctx⟦arrow p q, west i p⟧ ⟶ ActiveCat.mk ctx⟦west i q⟧ :=
  contextHom⟦_,_ | .actWest (.var _ 1) (.var _ 0)⟧

def actEast (j : d.East) (p q : d.Node) :
    ActiveCat.mk ctx⟦arrow p q, east j q⟧ ⟶ ActiveCat.mk ctx⟦east j p⟧ :=
  contextHom⟦_,_ | .actEast (.var _ 0) (.var _ 1)⟧

def join {i : d.West} {j : d.East} (p : d.Node) (h : d.canJoin i j) :
    ActiveCat.mk ctx⟦west i p, east j p⟧ ⟶ ActiveCat.mk ctx⟦Slot.join i j h⟧ :=
  contextHom⟦_,_ | .join (.var _ 0) (.var _ 1) _⟧

end SplitSeam

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar SplitSeam

namespace SplitSeam

structure Reverse (d e : SplitSeam.{0}) where
  node : d.Node → e.Node
  west : d.West → e.East
  east : d.East → e.West
  mark {p q} : d.Mark p q → e.Mark (node q) (node p)
  westMark {i q} : d.WestMark i q → e.EastMark (west i) (node q)
  eastMark {j p} : d.EastMark j p → e.WestMark (east j) (node p)
  map_canJoin {i j} : d.canJoin i j → e.canJoin (east j) (west i)

namespace Reverse

variable {d e : SplitSeam.{0}} (r : d.Reverse e) {x y : TermContext d.Slot}

def vertex : d.Vertex → e.Vertex
  | .node p => .node (r.node p)
  | .left i => .right (r.west i)
  | .right j => .left (r.east j)

def flip (a : DirectedEdge d.Vertex) : DirectedEdge e.Vertex := ⟨r.vertex a.dst, r.vertex a.src⟩

def slot : d.Slot → e.Slot
  | .arrow p q => .arrow (r.node q) (r.node p)
  | .west i q => .east (r.west i) (r.node q)
  | .east j p => .west (r.east j) (r.node p)
  | .join i j h => .join (r.east j) (r.west i) (r.map_canJoin h)

def key : d.Key → e.Key
  | .act k => .act (r.mark k)
  | .west k => .east (r.westMark k)
  | .east k => .west (r.eastMark k)

theorem slot_endpoints (c : d.Slot) :
    (r.slot c).endpoints = r.flip c.endpoints := by
  cases c <;> rfl

theorem slot_key (k : d.Key) :
    (r.key k).slot = r.slot k.slot := by
  cases k <;> rfl

def symbol : Symbol x → Symbol (x.post r.slot)
  | .var i _ => .var i ()
  | .key k => .key (r.key k)

def letter (a : Letter x) : Letter (x.post r.slot) :=
  ⟨r.symbol a.sym, 1⟩

theorem profile (a : Letter x) :
    (r.letter a).profile = r.flip a.profile := by
  rcases a with ⟨(⟨i,_⟩|k),_⟩
  · exact r.slot_endpoints _
  · cases k <;> rfl

theorem runs {a : DirectedEdge d.Vertex} {l : Word x} (h : Runs Letter.profile a l) :
    Runs Letter.profile (r.flip a) (l.reverse.map r.letter) := by
  induction l generalizing a with
  | nil => exact congrArg r.vertex (Eq.symm h)
  | cons i l ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    refine (ih h.2).append ?_
    exact ⟨(congrArg DirectedEdge.src (r.profile i)).symm,
      (congrArg DirectedEdge.dst (r.profile i)).trans (congrArg r.vertex h.1.symm)⟩

theorem weight_flip (w : Symbol (x.post r.slot) → ℤ) (l : Word x) :
    weight w (l.reverse.map r.letter) = weight (w ∘ r.symbol) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, weight_append, weight_cons, ih]
    rw [weight_nil, add_zero, weight_cons]
    exact add_comm ..

def term {c : d.Slot} (t : Term x c) : Term (x.post r.slot) (r.slot c) where
  support := t.support
  word _ := (t.word ()).reverse.map r.letter
  spans _ := spans_of (by
    change Runs _ (r.slot c).endpoints _
    rw [r.slot_endpoints]
    exact r.runs (t.spans ()).runs)
  linear w hw := by
    have h : (fun k => w (.key (r.key k))) = 0 := by
      funext k
      exact congrFun (show (fun j => w (.key j)) = 0 from hw) (r.key k)
    have e := t.linear (w ∘ r.symbol) h
    rw [Fintype.sum_unique, weight_flip]
    rw [Fintype.sum_unique] at e
    exact e

private theorem expand_flip (l : Word x) (f : ∀ i, Term y (x.color i)) :
    (expand (Expr.write f) l).reverse.map r.letter =
      expand (Expr.write (x := x.post r.slot) (y := y.post r.slot) (fun i => r.term (f i)))
        (l.reverse.map r.letter) := by
  rw [expand, List.reverse_flatMap, List.map_flatMap, expand, List.flatMap_map]
  congr 1
  funext i
  rcases i with ⟨(⟨j,_⟩|k),_⟩
  · change ((((f j).word ()).map id).reverse.map r.letter) =
      (((f j).word ()).reverse.map r.letter).map id
    rw [List.map_id, List.map_id]
  · rfl

def rename : SubstitutionMap r.slot where
  term := r.term
  support _ := rfl
  variable_eq _ _ := ext_term rfl
  substitution t f _ _ := ext_term (r.expand_flip (t.word ()) f)

theorem word {c} (t : Term x c) :
    (r.rename.term t).word () = (t.word ()).reverse.map r.letter :=
  rfl

end Reverse
end SplitSeam

end

end OAI.CategoryTheory.DG

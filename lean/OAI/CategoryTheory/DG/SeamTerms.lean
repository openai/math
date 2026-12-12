import Mathlib.Data.Multiset.Pairwise
import OAI.CategoryTheory.DG.WordGrammar

/-!
Terms record the multiplicities of input variables and represent composition, module actions and
closure at a seam.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

variable {C : Type u} [WordGrammar C] {x y z : TermContext C} {c : C}
open WordGrammar

@[ext]
structure WordTerm (x : TermContext C) (c : C) where
  vars : Multiset x.Pos
  word (e : Edge c) : Word x
  spans (e) : Spans (arc e) (word e)
  linear (w : Symbol x → ℤ) (hw : (fun k => w (.key k)) ∈ charge) :
    ∑ e, weight w (word e) = (vars.map fun i => ∑ e, w (.var i e)).sum

namespace WordTerm

def ofExpr (t : Expr x c) : WordTerm x c where
  vars := t.support.val
  word := t.word
  spans := t.spans
  linear := t.linear

theorem ofExpr_injective : Function.Injective (@ofExpr C _ x c) := fun _ _ h =>
  Expr.ext (Finset.val_injective (congrArg vars h)) (congrArg word h)

def term (t : WordTerm x c) (ht : t.vars.Nodup) : Expr x c where
  support := ⟨t.vars,ht⟩
  word := t.word
  spans := t.spans
  linear := t.linear

def var (x : TermContext C) (i : x.Pos) : WordTerm x (x.color i) :=
  ofExpr (Expr.var x i)

@[simp]
theorem var_vars (i : x.Pos) : (var x i).vars = {i} := rfl

def asVar (x : TermContext C) (i : x.Pos) (c : C) (h : x.color i = c) : WordTerm x c :=
  h ▸ var x i

@[simp]
theorem asVar_vars (i : x.Pos) (h : x.color i = c) :
    (asVar x i c h).vars = {i} := by
  subst c; rfl

abbrev Tuple (x y : TermContext C) := ∀ i : y.Pos, WordTerm x (y.color i)

def terms (f : x ⟶ y) : Tuple x y := fun i => ofExpr (f.term i)

def occurrences (f : Tuple x y) : Multiset x.Pos := ∑ i, (f i).vars

theorem occurrences_bind (f : Tuple x y) :
    occurrences f = Finset.univ.val.bind (fun i => (f i).vars) := rfl

def compile (f : Tuple x y) (hf : (occurrences f).Nodup) : x ⟶ y where
  term i := (f i).term ((Multiset.nodup_bind.mp hf).1 i (Finset.mem_univ i))
  apart := by
    intro i j a hi hj
    by_contra ne
    have pw := (Multiset.nodup_bind.mp hf).2
    have d : Disjoint (f i).vars (f j).vars :=
      pw.forall (Finset.mem_univ i) (Finset.mem_univ j) ne
    exact Multiset.disjoint_left.mp d hi hj

def activeMap (f : Tuple x y) (hf : occurrences f = Finset.univ.val) :
    (ActiveCat.mk x ⟶ ActiveCat.mk y) where
  underlying := compile f (hf ▸ Finset.univ.nodup)
  active := (TermContext.active_iff _).mpr <| by
    intro a
    have hm : a ∈ occurrences f := hf ▸ Finset.mem_univ a
    obtain ⟨i,-,hi⟩ := Multiset.mem_bind.mp hm
    exact ⟨i,hi⟩

theorem arrow_ext {f g : x ⟶ y} (h : ∀ i, terms f i = terms g i) : f = g :=
  TermContext.hom_ext fun i => ofExpr_injective (h i)

def expandSymbol (f : Tuple x y) : Symbol y → Word x
  | .var i e => (f i).word e
  | .key k => [.key k]

theorem expandSymbol_terms (f : x ⟶ y) :
    expandSymbol (terms f) = Expr.write f.term := by
  funext s
  cases s <;> rfl

def sub (t : WordTerm y c) (f : Tuple x y) : WordTerm x c where
  vars := t.vars.bind fun i => (f i).vars
  word e := expand (expandSymbol f) (t.word e)
  spans e := (t.spans e).expand _ fun
    | .var i d => (f i).spans d
    | .key k => Spans.one (.key k)
  linear w hw := by
    simp_rw [weight_expand]
    rw [t.linear, Multiset.map_bind, Multiset.sum_bind]
    · exact congrArg Multiset.sum <|
        Multiset.map_congr rfl (fun i _ => (f i).linear w hw)
    · simpa only [expandSymbol, weight_cons, weight_nil, add_zero] using hw

@[simp]
theorem vars_sub (t : WordTerm y c) (f : Tuple x y) :
    (t.sub f).vars = t.vars.bind (fun i => (f i).vars) := rfl

theorem sub_word (t : WordTerm y c) (f : Tuple x y) (e : Edge c) :
    (t.sub f).word e = expand (expandSymbol f) (t.word e) := rfl

@[simp]
theorem var_sub (f : Tuple x y) (i) :
    (var y i).sub f = f i :=
  WordTerm.ext (by simp) (funext fun e => expand_atom (expandSymbol f) (.var i e))

@[simp]
theorem sub_vars (t : WordTerm x c) : t.sub (var x) = t :=
  WordTerm.ext ((Multiset.bind_singleton _ id).trans (Multiset.map_id' _)) <| funext fun e =>
    (expand_map id (expandSymbol (var x)) (by rintro (_|_) <;> rfl) (t.word e)).trans
      (List.map_id _)

theorem sub_sub (t : WordTerm z c) (f : Tuple y z) (g : Tuple x y) :
    (t.sub f).sub g = t.sub (fun i => (f i).sub g) := by
  have hw : (fun s => expand (expandSymbol g) (expandSymbol f s)) = expandSymbol (fun i => (f i).sub g) := by
    funext s
    cases s with
    | var => rfl
    | key k => exact expand_atom (expandSymbol g) (.key k)
  refine WordTerm.ext Multiset.bind_assoc <| funext fun e => ?_
  rw [sub_word, sub_word, sub_word, expand_expand, hw]

/-- Action of an arrow (presheaf). -/
def pullback (t : WordTerm y c) (f : x ⟶ y) : WordTerm x c := t.sub (terms f)

theorem terms_comp (f : x ⟶ y) (g : y ⟶ z) (j) :
    terms (f ≫ g) j = (terms g j).pullback f := by
  refine WordTerm.ext ?_ ?_
  · let a := (g.term j).support
    let b i := (f.term i).support
    have hf : (a : Set _).PairwiseDisjoint b := by
      intro i _ k _ ne
      exact Finset.disjoint_left.mpr fun _ h h' => ne (f.apart h h')
    change (a.biUnion b).val = a.val.bind (fun i => (b i).val)
    rw [← Finset.disjiUnion_eq_biUnion _ _ hf, Finset.disjiUnion_val]
  · funext e
    rw [pullback, sub_word, expandSymbol_terms]
    rfl

@[simp]
theorem pullback_id (t : WordTerm x c) : t.pullback (𝟙 x) = t := t.sub_vars

theorem pullback_comp (t : WordTerm z c) (f : x ⟶ y) (g : y ⟶ z) :
    t.pullback (f ≫ g) = (t.pullback g).pullback f := by
  rw [pullback, pullback, pullback, sub_sub, funext (terms_comp f g)]
  rfl

@[simp]
theorem pullback_var (f : x ⟶ y) (i) : (var y i).pullback f = terms f i := var_sub _ _

@[simp]
theorem terms_select (r : y.Pos → x.Pos) (hr : Function.Injective r)
    (hc : ∀ i, x.color (r i) = y.color i) (i) :
    terms (x.select y r hr hc) i = asVar x (r i) _ (hc i) := by
  suffices ∀ c (h : x.color (r i) = c),
      ofExpr (x.asVar (r i) c h) = asVar x (r i) c h from this _ _
  intro c h; subst c; rfl

def nil : Tuple x ctx⟦⟧ := fun i => Fin.elim0 i

def cons (a : WordTerm x c) (f : Tuple x y) : Tuple x (y.cons c) :=
  Fin.cons a f

@[simp]
theorem occurrences_nil : occurrences (nil (x := x)) = 0 := Finset.sum_empty

@[simp]
theorem occurrences_cons (a : WordTerm x c) (f : Tuple x y) :
    occurrences (cons a f) = a.vars + occurrences f := Fin.sum_univ_succ _

end WordTerm

instance WordTerm.lenCons (c : C) (x : TermContext C) : NeZero (x.cons c).len := ⟨Nat.succ_ne_zero _⟩

scoped macro "vt⟦" as:term,* "⟧" : term => do
  as.getElems.foldrM (fun a f => `(WordTerm.cons $a $f)) (← `(WordTerm.nil))

scoped macro "contextHom⟦" x:term ", " y:term " | " as:term,* "⟧" : term =>
  `(WordTerm.activeMap (x := $x) (y := $y) vt⟦$as,*⟧ (by exact of_decide_eq_true rfl))

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open WordGrammar

structure Seam where
  Node : Type u
  Mark : Node → Node → Type u
  Closed : Prop := False

namespace Seam

/-- Seam colors. -/
inductive Color (s : Seam.{u})
  | arrow (p q : s.Node)
  | bimodule (p q : s.Node)
  | join (h : s.Closed)

open Color
variable {s : Seam.{u}} {p q r : s.Node}

inductive BoundaryVertex (s : Seam.{u})
  | node (p : s.Node)
  | left
  | right

@[ext]
structure Generator (s : Seam.{u}) where
  src : s.Node
  dst : s.Node
  name : s.Mark src dst

namespace Color

def Edge : s.Color → Type
  | arrow .. => Unit
  | bimodule .. => Bool
  | join .. => Unit

@[implicit_reducible] def edges : (c : s.Color) → Fintype (Edge c)
  | arrow .. => inferInstanceAs (Fintype Unit)
  | bimodule .. => inferInstanceAs (Fintype Bool)
  | join .. => inferInstanceAs (Fintype Unit)

def arc : {c : s.Color} → Edge c → DirectedEdge s.BoundaryVertex
  | arrow p q, _ => ⟨.node p, .node q⟩
  | bimodule _ q, false => ⟨.left, .node q⟩
  | bimodule p _, true => ⟨.node p, .right⟩
  | join _, _ => ⟨.left, .right⟩

instance : WordGrammar s.Color where
  Vertex := s.BoundaryVertex
  Key := s.Generator
  Edge := Edge
  finite := edges
  arc := arc
  path m := ⟨.node m.src, .node m.dst⟩

instance (c : s.Color) : Nonempty (WordGrammar.Edge c) := by
  cases c
  · exact ⟨()⟩
  · exact ⟨false⟩
  · exact ⟨()⟩

end Color

@[ext]
structure ArrowColor (s : Seam.{u}) where
  src : s.Node
  dst : s.Node

instance : WordGrammar s.ArrowColor where
  Vertex := s.Node
  Key := s.Generator
  Edge _ := Unit
  arc {c} _ := ⟨c.src,c.dst⟩
  path m := ⟨m.src,m.dst⟩

instance (c : s.ArrowColor) : Nonempty (WordGrammar.Edge c) := ⟨()⟩

def ArrowColor.includeColor (c : s.ArrowColor) : s.Color := arrow c.src c.dst

/-- `ArrowColor` inclusion. -/
def arrowColorWordMap (s : Seam.{u}) : WordMap (ArrowColor.includeColor (s := s)) where
  vertex := BoundaryVertex.node
  key := id
  edge _ := Equiv.refl _
  key_path _ := rfl
  edge_arc _ _ := rfl
  preservesCharge h := h
  edgeLabelsMap := EdgeLabels.erase _ _

structure Change (s : Seam.{u}) (t : Seam.{u'}) where
  node : s.Node → t.Node
  mark {p q : s.Node} : s.Mark p q → t.Mark (node p) (node q)
  closed : s.Closed → t.Closed

namespace Change
variable {t : Seam.{u'}} (f : s.Change t)

@[simps]
def generator (m : s.Generator) : t.Generator := ⟨_, _, f.mark m.name⟩

def boundaryVertex : s.BoundaryVertex → t.BoundaryVertex
  | .node p => .node (f.node p)
  | .left => .left
  | .right => .right

def color : s.Color → t.Color
  | arrow p q => arrow (f.node p) (f.node q)
  | bimodule p q => bimodule (f.node p) (f.node q)
  | join h => join (f.closed h)

def edge : (c : s.Color) → Color.Edge c ≃ Color.Edge (f.color c)
  | arrow .. => Equiv.refl _
  | bimodule .. => Equiv.refl _
  | join .. => Equiv.refl _

def wordMap : WordMap f.color where
  vertex := f.boundaryVertex
  key := f.generator
  edge := f.edge
  key_path _ := rfl
  edge_arc c e := by cases c <;> cases e <;> rfl
  preservesCharge {w} hw := by
    change w = 0 at hw
    subst w
    exact rfl
  edgeLabelsMap := EdgeLabels.erase _ _

end Change

end Seam

/-! Constructors by binary action. -/
open Seam Seam.Color

namespace WordTerm

variable {s : Seam.{u}} {x y : TermContext s.Color} {p q r t : s.Node}

private theorem spans_plain {a : DirectedEdge s.BoundaryVertex} {l : Word x}
    (h : Runs Letter.profile a l) : Spans a l where
  runs := h
  fits _ _ := trivial
  order :=  List.pairwise_of_forall (fun _ _ => trivial)

theorem sum_arrow (f : WordGrammar.Edge (arrow p q) → ℤ) : ∑ e, f e = f () :=
  Fintype.sum_unique (ι := Unit) _

theorem sum_module (f : WordGrammar.Edge (bimodule p q) → ℤ) : ∑ e, f e = f true + f false :=
  Fintype.sum_bool _

theorem sum_join {h : s.Closed} (f : WordGrammar.Edge (join h) → ℤ) : ∑ e, f e = f () :=
  Fintype.sum_unique (ι := Unit) _

def unit (x : TermContext s.Color) (p : s.Node) : WordTerm x (arrow p p) where
  vars := 0
  word _ := []
  spans _ := spans_plain rfl
  linear _ _ := by simp

def mark (x : TermContext s.Color) (m : s.Mark p q) : WordTerm x (arrow p q) where
  vars := 0
  word _ := [.key ⟨p,q,m⟩]
  spans _ := Spans.one (Symbol.key (x := x) ⟨p,q,m⟩)
  linear w hw := by
    change (fun k => w (.key k)) = 0 at hw
    rw [sum_arrow, weight_cons, weight_nil, add_zero, Multiset.map_zero, Multiset.sum_zero]
    exact congrFun hw ⟨p,q,m⟩

def stack (a : WordTerm x (arrow p q)) (b : WordTerm x (arrow q r)) : WordTerm x (arrow p r) where
  vars := a.vars + b.vars
  word _ := a.word () ++ b.word ()
  spans _ := spans_plain ((a.spans ()).runs.append (b.spans ()).runs)
  linear w hw := by
    rw [Multiset.map_add, Multiset.sum_add, ← a.linear w hw, ← b.linear w hw]
    simp only [sum_arrow, weight_append]

def left (a : WordTerm x (arrow p q)) (m : WordTerm x (bimodule q r)) : WordTerm x (bimodule p r) where
  vars := a.vars + m.vars
  word e := cond e (a.word () ++ m.word true) (m.word false)
  spans
    | true => spans_plain ((a.spans ()).runs.append (m.spans true).runs)
    | false => m.spans false
  linear w hw := by
    rw [Multiset.map_add, Multiset.sum_add, ← a.linear w hw, ← m.linear w hw]
    simp [sum_arrow, sum_module, weight_append, add_assoc]

def right (m : WordTerm x (bimodule p q)) (a : WordTerm x (arrow q r)) : WordTerm x (bimodule p r) where
  vars := m.vars + a.vars
  word e := cond e (m.word true) (m.word false ++ a.word ())
  spans
    | true => m.spans true
    | false => spans_plain ((m.spans false).runs.append (a.spans ()).runs)
  linear w hw := by
    rw [Multiset.map_add, Multiset.sum_add, ← m.linear w hw, ← a.linear w hw]
    simp [sum_arrow, sum_module, weight_append, add_assoc]

def close (m : WordTerm x (bimodule p p)) (h : s.Closed) : WordTerm x (join h) where
  vars := m.vars
  word _ := m.word false ++ m.word true
  spans _ := spans_plain ((m.spans false).runs.append (m.spans true).runs)
  linear w hw := by
    rw [← m.linear w hw, sum_join, sum_module, weight_append, add_comm]

@[simp]
theorem unit_vars (p : s.Node) : (WordTerm.unit x p).vars = 0 := rfl

@[simp]
theorem mark_vars (m : s.Mark p q) : (WordTerm.mark x m).vars = 0 := rfl

@[simp]
theorem stack_vars (a : WordTerm x (arrow p q)) (b : WordTerm x (arrow q r)) :
    (a.stack b).vars = a.vars + b.vars := rfl

@[simp]
theorem right_vars (m : WordTerm x (bimodule p q)) (a : WordTerm x (arrow q r)) :
    (m.right a).vars = m.vars + a.vars := rfl

@[simp]
theorem close_vars (m : WordTerm x (bimodule p p)) (h : s.Closed) :
    (m.close h).vars = m.vars := rfl

@[simp]
theorem unit_sub (p : s.Node) (f : Tuple x y) :
    (WordTerm.unit y p).sub f = WordTerm.unit x p := by
  apply WordTerm.ext
  · simp
  · funext i
    simp [WordTerm.unit, sub_word, expand]

@[simp]
theorem pullback_unit (p : s.Node) (f : x ⟶ y) :
    (WordTerm.unit y p).pullback f = WordTerm.unit x p :=
  unit_sub p (terms f)

@[simp]
theorem mark_sub (m : s.Mark p q) (f : Tuple x y) :
    (WordTerm.mark y m).sub f = WordTerm.mark x m := by
  apply WordTerm.ext
  · simp
  · funext i
    simp [WordTerm.mark, sub_word, expandSymbol, Letter.key, expand_atom]

@[simp]
theorem stack_sub (a : WordTerm y (arrow p q)) (b : WordTerm y (arrow q r)) (f : Tuple x y) :
    (WordTerm.stack a b).sub f = WordTerm.stack (a.sub f) (b.sub f) := by
  apply WordTerm.ext
  · simp
  · funext i
    set_option backward.isDefEq.respectTransparency false in simp [WordTerm.stack, sub_word, expand]

@[simp]
theorem pullback_stack (a : WordTerm y (arrow p q)) (b : WordTerm y (arrow q r)) (f : x ⟶ y) :
    (WordTerm.stack a b).pullback f = WordTerm.stack (a.pullback f) (b.pullback f) :=
  stack_sub a b (terms f)

@[simp]
theorem left_vars (a : WordTerm y (arrow p q)) (m : WordTerm y (bimodule q r)) :
    (WordTerm.left a m).vars = a.vars + m.vars := rfl

@[simp]
theorem left_sub (a : WordTerm y (arrow p q)) (m : WordTerm y (bimodule q r)) (f : Tuple x y) :
    (WordTerm.left a m).sub f = WordTerm.left (a.sub f) (m.sub f) := by
  apply WordTerm.ext
  · simp
  · funext i
    cases i <;> set_option backward.isDefEq.respectTransparency false in simp [WordTerm.left, sub_word, expand]

@[simp]
theorem pullback_left (a : WordTerm y (arrow p q)) (m : WordTerm y (bimodule q r)) (f : x ⟶ y) :
    (WordTerm.left a m).pullback f = WordTerm.left (a.pullback f) (m.pullback f) :=
  left_sub a m (terms f)

@[simp]
theorem right_sub (m : WordTerm y (bimodule p q)) (a : WordTerm y (arrow q r)) (f : Tuple x y) :
    (WordTerm.right m a).sub f = WordTerm.right (m.sub f) (a.sub f) := by
  apply WordTerm.ext
  · simp
  · funext i
    cases i <;> set_option backward.isDefEq.respectTransparency false in simp [WordTerm.right, sub_word, expand]

@[simp]
theorem pullback_right (m : WordTerm y (bimodule p q)) (a : WordTerm y (arrow q r)) (f : x ⟶ y) :
    (WordTerm.right m a).pullback f = WordTerm.right (m.pullback f) (a.pullback f) :=
  right_sub m a (terms f)

@[simp]
theorem close_sub (m : WordTerm y (bimodule p p)) (h : s.Closed) (f : Tuple x y) :
    (WordTerm.close m h).sub f = WordTerm.close (m.sub f) h := by
  apply WordTerm.ext
  · simp
  · funext i
    set_option backward.isDefEq.respectTransparency false in simp [WordTerm.close, sub_word, expand]

@[simp]
theorem pullback_close (m : WordTerm y (bimodule p p)) (h : s.Closed) (f : x ⟶ y) :
    (WordTerm.close m h).pullback f = WordTerm.close (m.pullback f) h :=
  close_sub m h (terms f)

@[simp]
theorem unit_stack (a : WordTerm x (arrow p q)) :
    WordTerm.stack (WordTerm.unit _ _) a = a := by
  apply WordTerm.ext
  · simp
  · funext e
    cases e; simp [WordTerm.unit, WordTerm.stack]

@[simp]
theorem stack_unit (a : WordTerm x (arrow p q)) :
    WordTerm.stack a (WordTerm.unit _ _) = a := by
  apply WordTerm.ext
  · simp
  · funext e
    cases e; simp [WordTerm.unit, WordTerm.stack]

@[simp]
theorem stack_assoc (a : WordTerm x (arrow p q)) (b : WordTerm x (arrow q r)) (d : WordTerm x (arrow r t)) :
    WordTerm.stack (WordTerm.stack a b) d = WordTerm.stack a (WordTerm.stack b d) := by
  apply WordTerm.ext
  · simp [add_assoc]
  · funext e
    cases e; simp [WordTerm.stack]

@[simp]
theorem unit_left (m : WordTerm x (bimodule q r)) :
    WordTerm.left (WordTerm.unit _ _) m = m := by
  apply WordTerm.ext
  · simp
  · funext e
    cases e <;> simp [WordTerm.unit, WordTerm.left]

@[simp]
theorem right_unit (m : WordTerm x (bimodule q r)) :
    WordTerm.right m (WordTerm.unit _ _) = m := by
  apply WordTerm.ext
  · simp
  · funext e
    cases e <;> simp [WordTerm.unit, WordTerm.right]

@[simp]
theorem left_left (a : WordTerm x (arrow p q)) (b : WordTerm x (arrow q r)) (n : WordTerm x (bimodule r t)) :
    WordTerm.left a (WordTerm.left b n) = WordTerm.left (WordTerm.stack a b) n := by
  apply WordTerm.ext
  · simp [add_assoc]
  · funext e
    cases e <;> simp [WordTerm.stack, WordTerm.left]

@[simp]
theorem right_right (k : WordTerm x (bimodule t p)) (a : WordTerm x (arrow p q)) (b : WordTerm x (arrow q r)) :
    WordTerm.right (WordTerm.right k a) b = WordTerm.right k (WordTerm.stack a b) := by
  apply WordTerm.ext
  · simp [add_assoc]
  · funext e
    cases e <;> simp [WordTerm.stack, WordTerm.right]

@[simp]
theorem right_left (a : WordTerm x (arrow p q)) (m : WordTerm x (bimodule q r)) (d : WordTerm x (arrow r t)) :
    WordTerm.right (WordTerm.left a m) d = WordTerm.left a (WordTerm.right m d) := by
  apply WordTerm.ext
  · simp [add_assoc]
  · funext e
    cases e <;> simp [WordTerm.left, WordTerm.right]

@[simp]
theorem close_right (l : WordTerm x (bimodule q p)) (a : WordTerm x (arrow p q)) (h : s.Closed) :
    WordTerm.close (WordTerm.right l a) h = WordTerm.close (WordTerm.left a l) h := by
  apply WordTerm.ext
  · simp [add_comm]
  · funext e
    cases e; simp [WordTerm.left, WordTerm.right, WordTerm.close]

end WordTerm

namespace Seam
variable {s : Seam.{u}}

def stack (p q r : s.Node) :
    ActiveCat.mk ctx⟦arrow p q, arrow q r⟧ ⟶ ActiveCat.mk ctx⟦arrow p r⟧ :=
  contextHom⟦_, _ | .stack (.var _ 0) (.var _ 1)⟧

def unit (p : s.Node) :
    ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk ctx⟦arrow p p⟧ :=
  contextHom⟦_, _ | .unit _ _⟧

def mark {p q : s.Node} (m : s.Mark p q) :
    ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk ctx⟦arrow p q⟧ :=
  contextHom⟦_, _ | .mark _ m⟧

def left (p q r : s.Node) :
    ActiveCat.mk ctx⟦arrow p q, bimodule q r⟧ ⟶ ActiveCat.mk ctx⟦bimodule p r⟧ :=
  contextHom⟦_, _ | .left (.var _ 0) (.var _ 1)⟧

def right (p q r : s.Node) :
    ActiveCat.mk ctx⟦arrow q r, bimodule p q⟧ ⟶ ActiveCat.mk ctx⟦bimodule p r⟧ :=
  contextHom⟦_, _ | .right (.var _ 1) (.var _ 0)⟧

def close (p : s.Node) (h : s.Closed) :
    ActiveCat.mk ctx⟦bimodule p p⟧ ⟶ ActiveCat.mk ctx⟦join h⟧ :=
  contextHom⟦_, _ | .close (.var _ 0) _⟧

theorem balance (p q : s.Node) (h : s.Closed) :
    left p q p ≫ close p h = right q p q ≫ close q h := by
  apply ActiveCat.Hom.ext
  apply WordGrammar.hom_ext
  intro i
  cases i using Fin.cases
  · funext e
    cases e
    rfl
  · exact Fin.elim0 ‹_›

end Seam

end

end OAI.CategoryTheory.DG

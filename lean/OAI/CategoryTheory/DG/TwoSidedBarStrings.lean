import OAI.CategoryTheory.DG.SlotBundles

/-!
The contexts of the two-sided bar have a module slot at either end. Operations joining the ends
factor through such contexts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

namespace SplitSeam.Pair
open VertexString WordGrammar
set_option backward.isDefEq.respectTransparency false

variable {d : SplitSeam.{u}} (p : d.Pair) {l m : VertexString d.Node}
open Slot

/-- Context functor. -/
abbrev twoSidedBar : VertexString d.Node ⥤ ActiveCat (TermContext d.Slot) :=
  cyclicBar d.toSeam ⋙ p.preservesCuts.activeCat

abbrev joinContext (h : d.Closed) :=
  ActiveCat.mk ctx⟦Slot.join _ _ (p.opens h)⟧

/-- Closing arrow. -/
def joinMap (h : d.Closed) (l : VertexString d.Node) :
    p.twoSidedBar.obj l ⟶ p.joinContext h :=
  p.preservesCuts.activeCat.map (cycle l h)

@[reassoc]
theorem map_joinMap (h : d.Closed) (g : l ⟶ m) :
    p.twoSidedBar.map g ≫ p.joinMap h m = p.joinMap h l := by
  have e := (augmentation d.toSeam h).naturality g
  erw [const_obj_map, comp_id] at e
  exact (p.preservesCuts.activeCat.map_comp _ _).symm.trans
    (congrArg p.preservesCuts.activeCat.map e)

private def castEdge (x : TermContext d.toSeam.Color) (i : x.Pos) (c : d.toSeam.Color)
    (h : x.color i = c) (e : Edge c) : Edge (x.color i) :=
  h.symm ▸ e

private theorem bij_castEdge (x : TermContext d.toSeam.Color) (i : x.Pos)
    (c : d.toSeam.Color) (h : x.color i = c) :
    Function.Bijective (castEdge x i c h) := by subst c; exact Function.bijective_id

private def blockPos (x : TermContext d.toSeam.Color) (i : x.Pos)
    (c : d.toSeam.Color) (h : x.color i = c) (e : Edge c) :
    (x.blocks p.block).Pos :=
  p.bundle.place i (castEdge _ i c h e)

private theorem mapWord_blockPos (x : TermContext d.toSeam.Color) (i : x.Pos)
    (c : d.toSeam.Color) (h : x.color i = c) (e : Edge c) :
    p.bundle.mapWord ((WordTerm.asVar x i c h).word e) = [.var (p.blockPos x i c h e) ()] := by
  subst c; rfl

private theorem blockPos_color (x : TermContext d.toSeam.Color) (i : x.Pos)
    (c : d.toSeam.Color) (h : x.color i = c) (e : Edge c) :
    (x.blocks p.block).color (p.blockPos x i c h e) =
      (p.block c).color (p.edge c e) := by
  subst c; exact x.color_block p.block _ _

private theorem place_inj (x : TermContext d.toSeam.Color)
    (i j : x.Pos) (e e')
    (h : p.bundle.place i e = p.bundle.place j e') : i = j :=
  congrArg Sigma.fst ((x.blocksEquiv _).injective h)

private theorem blockPos_inj (x : TermContext d.toSeam.Color) (i : x.Pos)
    (c : d.toSeam.Color) (h : x.color i = c) :
    Function.Injective (p.blockPos x i c h) := by
  subst c
  intro e e' h
  exact (p.edge _).injective (eq_of_heq (Sigma.mk.inj ((x.blocksEquiv _).injective h)).2)

private def slotIndex (l : VertexString d.Node) :
    Fin l.n ⊕ Bool → (p.twoSidedBar.obj l).underlying.Pos
  | .inl i => p.blockPos l.barContext _ _ (l.barContext_gap i) ()
  | .inr e => p.blockPos l.barContext _ _ l.barContext_top e

private theorem bij_slotIndex (l : VertexString d.Node) : Function.Bijective (p.slotIndex l) := by
  constructor
  · rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Fin.castSucc_injective _ (p.place_inj _ _ _ _ _ h))
    · exact absurd (p.place_inj _ _ _ _ _ h) (ne_of_lt i.castSucc_lt_last)
    · exact absurd (p.place_inj _ _ _ _ _ h.symm) (ne_of_lt j.castSucc_lt_last)
    · exact congrArg Sum.inr (p.blockPos_inj _ _ _ _ h)
  · refine p.bundle.by_place (y := l.barContext) ?_
    intro i
    induction i using Fin.lastCases with
    | last =>
      intro e
      obtain ⟨a, rfl⟩ := (bij_castEdge _ _ _ l.barContext_top).2 e
      exact ⟨.inr a, rfl⟩
    | cast i =>
      intro e
      obtain ⟨a, rfl⟩ := (bij_castEdge _ _ _ (l.barContext_gap i)).2 e
      exact ⟨.inl i, rfl⟩

def slotEquiv (l : VertexString d.Node) : Fin l.n ⊕ Bool ≃ (p.twoSidedBar.obj l).underlying.Pos :=
  Equiv.ofBijective _ (p.bij_slotIndex l)

theorem color_gap (l : VertexString d.Node) (i : Fin l.n) :
    (p.twoSidedBar.obj l).underlying.color (p.slotEquiv l (.inl i)) =
      arrow (l.color i.castSucc) (l.color i.succ) :=
  p.blockPos_color _ _ _ (l.barContext_gap i) ()

theorem color_west (l : VertexString d.Node) :
    (p.twoSidedBar.obj l).underlying.color (p.slotEquiv l (.inr false)) =
      Slot.west p.west (l.color 0) :=
  p.blockPos_color _ _ _ l.barContext_top false

theorem color_east (l : VertexString d.Node) :
    (p.twoSidedBar.obj l).underlying.color (p.slotEquiv l (.inr true)) =
      Slot.east p.east (l.color l.top) :=
  p.blockPos_color _ _ _ l.barContext_top true

variable {x y : ActiveCat (TermContext d.Slot)}

/-- Words in the slots. -/
def rowWord (f : x ⟶ y) (i : y.underlying.Pos) : Word x.underlying :=
  (f.underlying.term i).word ()

structure PathWord {x : TermContext d.Slot} (a : DirectedEdge d.Vertex) (w : Word x) : Prop where
  runs : Runs Letter.profile a w

private theorem row_runs (f : x ⟶ y) (i : y.underlying.Pos) :
    PathWord (y.underlying.color i).endpoints (rowWord f i) :=
  ⟨((f.underlying.term i).spans ()).runs⟩

private theorem row_ext {f g : x ⟶ y}
    (h : ∀ i, rowWord f i = rowWord g i) : f = g :=
  ActiveCat.Hom.ext (ext_arrow h)

def westWord (f : x ⟶ p.twoSidedBar.obj l) (i : l.Pos) : Word x.underlying :=
  rowWord (f ≫ p.twoSidedBar.map (l.vertex i)) (0 : Fin 2)

def eastWord (f : x ⟶ p.twoSidedBar.obj l) (i : l.Pos) : Word x.underlying :=
  rowWord (f ≫ p.twoSidedBar.map (l.vertex i)) (1 : Fin 2)

private def mapWord (f : x ⟶ p.twoSidedBar.obj l) (w : Word l.barContext) : Word x.underlying :=
  expand (WordGrammar.Expr.write f.underlying.term) (p.bundle.mapWord w)

private theorem mapWord_append (f : x ⟶ p.twoSidedBar.obj l) (w w') :
    p.mapWord f (w ++ w') = p.mapWord f w ++ p.mapWord f w' := by
  simp [mapWord, Bundle.mapWord, expand]

private theorem mapWord_gap (f : x ⟶ p.twoSidedBar.obj l) (i : Fin l.n) :
    p.mapWord f ((l.universalTerms.edgeTerm i).word ()) =
      rowWord f (p.slotEquiv l (.inl i)) := by
  erw [edgeTerm_universalTerms, mapWord, p.mapWord_blockPos, Letter.var, expand_atom]
  rfl

private theorem mapWord_edge (f : x ⟶ p.twoSidedBar.obj l) (e : Bool) :
    p.mapWord f (l.universalTerms.last.word e) =
      rowWord f (p.slotEquiv l (.inr e)) := by
  erw [last_universalTerms, mapWord, p.mapWord_blockPos, Letter.var, expand_atom]
  rfl

private theorem row_twoSidedBar (f : x ⟶ p.twoSidedBar.obj l)
    (r : ActiveCat.mk l.barContext ⟶ ActiveCat.mk m.barContext) (i e) :
    rowWord (f ≫ p.preservesCuts.activeCat.map r) (p.bundle.place i e) =
      p.mapWord f ((r.underlying.term i).word e) :=
  congrArg (expand (WordGrammar.Expr.write f.underlying.term))
    (p.bundle.arrow_place r.underlying i e)

private theorem vertex_term (i : l.Pos) (e : Bool) :
    ((barMap (l.vertex i)).underlying.term (Fin.last 0)).word e =
      (l.universalTerms.back i i).word e := rfl

private theorem row_vertex (f : x ⟶ p.twoSidedBar.obj l) (i : l.Pos) (e : Bool) :
    rowWord (f ≫ p.twoSidedBar.map (l.vertex i))
      ((p.slotEquiv _).toFun (.inr e)) =
      p.mapWord f ((l.universalTerms.back i i).word e) :=
  (p.row_twoSidedBar f (barMap (l.vertex i)) (Fin.last 0) e).trans
    (congrArg (p.mapWord f) (vertex_term i e))

private theorem mapWord_west (f : x ⟶ p.twoSidedBar.obj l) (i j : l.Pos) :
    p.westWord f j = p.mapWord f ((l.universalTerms.back i j).word false) := by
  refine (p.row_vertex f j false).trans ?_
  erw [← l.universalTerms.left _ _ _ (Fin.le_last i), ← l.universalTerms.left _ _ _ (Fin.le_last j)]
  rfl

private theorem mapWord_east (f : x ⟶ p.twoSidedBar.obj l) (i j : l.Pos) :
    p.eastWord f i = p.mapWord f ((l.universalTerms.back i j).word true) := by
  refine (p.row_vertex f i true).trans ?_
  erw [← l.universalTerms.right _ _ _ (Fin.zero_le j), ← l.universalTerms.right _ _ _
      (Fin.zero_le i)]
  rfl

theorem west_zero (f : x ⟶ p.twoSidedBar.obj l) :
    p.westWord f 0 = rowWord f (p.slotEquiv l (.inr false)) :=
  (p.mapWord_west f l.top 0).trans (p.mapWord_edge f false)

theorem east_top (f : x ⟶ p.twoSidedBar.obj l) :
    p.eastWord f l.top = rowWord f (p.slotEquiv l (.inr true)) :=
  (p.mapWord_east f l.top 0).trans (p.mapWord_edge f true)

theorem west_step (f : x ⟶ p.twoSidedBar.obj l) (i : Fin l.n) :
    p.westWord f i.succ =
      p.westWord f i.castSucc ++ rowWord f (p.slotEquiv l (.inl i)) := by
  refine (p.mapWord_west f l.top i.succ).trans ?_
  refine (congrArg (fun v : WordTerm l.barContext (.bimodule (l.color l.top)
          (l.color i.succ)) => p.mapWord f (v.word false))
    (l.universalTerms.right l.top _ _ i.castSucc_lt_succ.le).symm).trans ?_
  exact (p.mapWord_append f ((l.universalTerms.back l.top i.castSucc).word false)
      ((l.universalTerms.edgeTerm i).word ())).trans
    (congrArg₂ (· ++ ·) (p.mapWord_west f l.top i.castSucc).symm (p.mapWord_gap f i))

private theorem mapWord_joinMap (f : x ⟶ p.twoSidedBar.obj l) (h : d.Closed) :
    rowWord (f ≫ p.joinMap h l) (0 : Fin 1) =
      p.mapWord f ((l.universalTerms.close h).word ()) := by
  let a := p.bundle.arrow (l.cycle h).underlying
  have k : (a.term (0 : Fin 1)).word () =
      p.bundle.mapWord ((l.universalTerms.close h).word ()) :=
    p.bundle.arrow_place (l.cycle h).underlying (0 : Fin 1) ()
  exact congrArg (expand (WordGrammar.Expr.write f.underlying.term)) k

theorem row_joinMap (f : x ⟶ p.twoSidedBar.obj l) (h : d.Closed) (i : l.Pos) :
    rowWord (f ≫ p.joinMap h l) (0 : Fin 1) = p.westWord f i ++ p.eastWord f i := by
  erw [p.mapWord_joinMap, ← l.universalTerms.corner_close h i,
    p.mapWord_west f i, p.mapWord_east f i i, ← p.mapWord_append]
  rfl

private theorem west_map_generic {V : Type u} {l m : VertexString V}
    {C : Type u} [Category.{u} C] (F : VertexString V ⥤ C) {x : C}
    {α : Type u} (r : ∀ v, (x ⟶ F.obj (VertexString.one v)) → α)
    (g : l ⟶ m) (f : x ⟶ F.obj l) (i : m.Pos) :
    r _ ((f ≫ F.map g) ≫ F.map (m.vertex i)) = r _ (f ≫ F.map (l.vertex (g i))) := by
  induction g using VertexString.selection
  erw [assoc, ← map_comp]
  rfl

theorem west_map (g : l ⟶ m) (f : x ⟶ p.twoSidedBar.obj l) (i : m.Pos) :
    p.westWord (f ≫ p.twoSidedBar.map g) i = p.westWord f (g i) :=
  west_map_generic p.twoSidedBar (fun _ f => rowWord f (0 : Fin 2)) g f i

private theorem row_runs' (f : x ⟶ y) (i : y.underlying.Pos) (a : DirectedEdge d.Vertex)
    (ha : (y.underlying.color i).endpoints = a) (w : Word x.underlying) (hw : rowWord f i = w) :
    PathWord a w := by
  subst a w
  exact row_runs f i

theorem west_runs (f : x ⟶ p.twoSidedBar.obj l) (i : l.Pos) :
    PathWord ⟨Vertex.left p.west, Vertex.node (l.color i)⟩ (p.westWord f i) :=
  row_runs' (f ≫ p.twoSidedBar.map (l.vertex i)) (0 : Fin 2) _ rfl _ rfl

theorem east_runs (f : x ⟶ p.twoSidedBar.obj l) (i : l.Pos) :
    PathWord ⟨Vertex.node (l.color i), Vertex.right p.east⟩ (p.eastWord f i) :=
  row_runs' (f ≫ p.twoSidedBar.map (l.vertex i)) (1 : Fin 2) _ rfl _ rfl

variable {p} {h : d.Closed} {f : x ⟶ p.twoSidedBar.obj l}

private theorem reaches {a b c : d.Vertex} {w : Word x.underlying}
    (hb : PathWord ⟨a, b⟩ w) (hc : PathWord ⟨a, c⟩ w) :
    b = c := by
  induction w generalizing a with
  | nil => exact (show a = b from hb.runs).symm.trans hc.runs
  | cons _ _ ih => exact ih ⟨hb.runs.2⟩ ⟨hc.runs.2⟩

private theorem nonempty_length {a b : d.Vertex} {w : Word x.underlying}
    (ne : a ≠ b) (k : PathWord ⟨a, b⟩ w) : 0 < w.length := by
  cases w with
  | nil => exact (ne k.runs).elim
  | cons => simp

theorem west_take (h : d.Closed) (f : x ⟶ p.twoSidedBar.obj l) (i : l.Pos) :
    (rowWord (f ≫ p.joinMap h l) (0 : Fin 1)).take (p.westWord f i).length =
      p.westWord f i := by
  rw [p.row_joinMap f h i]
  simp

theorem west_length_mono (f : x ⟶ p.twoSidedBar.obj l) :
    Monotone (fun i => (p.westWord f i).length) := by
  intro i j e
  induction j, e using VertexString.between i with
  | base => exact le_rfl
  | step k _ ih =>
    refine le_trans ih ?_
    dsimp only
    rw [p.west_step, List.length_append]
    exact Nat.le_add_right ..

private theorem west_congr {g : x ⟶ p.twoSidedBar.obj m}
    (e : f ≫ p.joinMap h l = g ≫ p.joinMap h m)
    (i : l.Pos) (j : m.Pos)
    (k : (p.westWord f i).length = (p.westWord g j).length) :
    p.westWord f i = p.westWord g j := by
  rw [← west_take h f i, k, e, west_take]

theorem west_ext {g : x ⟶ p.twoSidedBar.obj l}
    (e : f ≫ p.joinMap h l = g ≫ p.joinMap h l)
    (k : ∀ i, (p.westWord f i).length = (p.westWord g i).length) : f = g := by
  have kw (i) := west_congr e i i (k i)
  apply row_ext
  intro i
  obtain ⟨i, rfl⟩ := (p.slotEquiv l).surjective i
  rcases i with j|(_|_)
  · apply List.append_cancel_left (as := p.westWord f j.castSucc)
    rw [← west_step, kw, kw, west_step]
  · rw [← west_zero, ← west_zero, kw]
  · rw [← east_top, ← east_top]
    apply List.append_cancel_left (as := p.westWord f l.top)
    rw [← p.row_joinMap f h, e, p.row_joinMap g h l.top, kw]

def Atomic (f : x ⟶ p.twoSidedBar.obj l) : Prop :=
  ∀ i, (rowWord f i).length = 1

theorem Atomic.west (a : Atomic f) (i : l.Pos) :
    (p.westWord f i).length = i.val.succ := by
  induction i using Fin.induction with
  | zero => rw [west_zero]; exact a _
  | succ i ih =>
    rw [west_step, List.length_append, ih, a]
    rfl

/-- Factorizations through the atomic one are unique. -/
theorem Atomic.lift (a : Atomic f)
    (g : x ⟶ p.twoSidedBar.obj m)
    (e : f ≫ p.joinMap h l = g ≫ p.joinMap h m) :
    ∃! q : l ⟶ m, f ≫ p.twoSidedBar.map q = g := by
  have map (j : m.Pos) :
      ∃ i : l.Pos, (p.westWord f i).length = (p.westWord g j).length := by
    have k : l.n + 1 + 1 = (p.westWord g j).length + (p.eastWord g j).length := by
      rw [← List.length_append, ← p.row_joinMap g h, ← e, p.row_joinMap f h l.top,
        List.length_append, a.west, east_top, a]
      rfl
    have := nonempty_length (by nofun) (p.west_runs g j)
    have := nonempty_length (by nofun) (p.east_runs g j)
    refine ⟨⟨(p.westWord g j).length - 1, by omega⟩, ?_⟩
    rw [a.west]
    exact Nat.sub_add_cancel (show 1 ≤ (p.westWord g j).length by omega)

  choose r kr using map
  let q : l ⟶ m := {
    atPos := r
    mono := by
      intro i j hij
      apply Nat.le_of_succ_le_succ
      rw [← a.west, ← a.west, kr, kr]
      exact west_length_mono g hij
    preservesColor := by
      intro j
      have w := p.west_runs g j
      rw [← west_congr e _ _ (kr j)] at w
      exact Vertex.node.inj (reaches (p.west_runs f (r j)) w)
  }
  have qr (j : m.Pos) : (p.westWord f (q j)).length = (p.westWord g j).length := kr j
  clear_value q
  refine ⟨q, west_ext (h := h) (by rw [assoc, map_joinMap, e]) (fun j => by rw [p.west_map, qr]),
    fun q' hq => VertexString.hom_ext (fun i => Fin.ext ?_)⟩
  apply Nat.succ.inj
  rw [← a.west, ← a.west, qr, ← p.west_map, hq]

/-! Realizing atomic paths. -/

private theorem eq_nil_of_east_endpoint (w : Word x.underlying) {i : d.East} (a : d.Vertex)
    (k : Runs Letter.profile ⟨Vertex.right i, a⟩ w) :
    w = [] ∧ Vertex.right i = a := by
  cases w with
  | nil => exact ⟨rfl,k⟩
  | cons b _ =>
    have e : Vertex.right i = (slot b.sym).endpoints.src :=
      k.1.trans (congrArg DirectedEdge.src (profile_symbol b.sym))
    generalize slot b.sym = c at e
    cases c <;> contradiction

private theorem after_word (a : d.Node) (i : d.East) (w : Word x.underlying)
    (k : Runs Letter.profile ⟨Vertex.node a, Vertex.right i⟩ w) (v : Word x.underlying) :
    ∃ (l : VertexString d.Node) (g : Fin l.n → Letter x.underlying) (e : Letter x.underlying)
      (acc : l.Pos → Word x.underlying),
      a = l.color 0 ∧
      (∀ j, (g j).profile = (arrow (l.color j.castSucc) (l.color j.succ)).endpoints) ∧
      e.profile = (Slot.east i (l.color l.top)).endpoints ∧
      acc 0 = v ∧
      (∀ j : Fin l.n, acc j.castSucc ++ [g j] = acc j.succ) ∧
      acc l.top ++ [e] = v ++ w := by
  induction w generalizing a v with
  | nil => cases k
  | cons b w ih =>
    have s : Vertex.node a = b.profile.src := k.1
    have t : Runs Letter.profile ⟨b.profile.dst, Vertex.right i⟩ w := k.2
    have r : b.profile = _ := profile_symbol b.sym
    rw [r] at s t
    generalize slot b.sym = c at r s t
    cases c with
    | west | join => contradiction

    | east =>
      cases s
      obtain ⟨rfl, eq⟩ := eq_nil_of_east_endpoint _ _ t
      cases eq
      exact ⟨VertexString.one a, Fin.elim0, b, fun _ => v, rfl, fun j => Fin.elim0 j,
        r, rfl, fun j => Fin.elim0 j, rfl⟩
    | arrow q r' =>
      cases s
      obtain ⟨l, g, e, acc, rfl, hg, he, h0, hs, hf⟩ := ih r' t (v ++ [b])
      refine ⟨cons a l, Fin.cases b g, e, Fin.cases v acc, rfl,
        Fin.cases r hg, he, rfl, Fin.cases h0.symm hs, ?_⟩
      exact hf.trans (List.append_assoc ..)

def HasNoJoin (x : TermContext d.Slot) : Prop :=
  ∀ i {a b h}, x.color i ≠ Slot.join a b h

theorem twoSidedBar_hasNoJoin (p : d.Pair) (l : VertexString d.Node) :
    HasNoJoin (p.twoSidedBar.obj l).underlying := by
  intro i
  obtain ⟨i, rfl⟩ := (p.slotEquiv l).surjective i
  rcases i with i|(_|_)
  · rw [p.color_gap]
    nofun
  · rw [p.color_west]
    nofun
  · rw [p.color_east]
    nofun

private theorem exists_bar_factorization (n : HasNoJoin x.underlying)
    (p : d.Pair) (w : Word x.underlying)
    (k : Runs Letter.profile ⟨Vertex.left p.west, Vertex.right p.east⟩ w) :
    ∃ (l : VertexString d.Node) (a : (p.twoSidedBar.obj l).underlying.Pos → Letter x.underlying)
      (acc : l.Pos → Word x.underlying),
      (∀ j, (a j).profile = ((p.twoSidedBar.obj l).underlying.color j).endpoints) ∧
      acc 0 = [a (p.slotEquiv l (.inr false))] ∧
      (∀ j : Fin l.n, acc j.castSucc ++ [a (p.slotEquiv l (.inl j))] = acc j.succ) ∧
      acc l.top ++ [a (p.slotEquiv l (.inr true))] = w := by
  cases w with
  | nil => cases k
  | cons b w =>
    have s : Vertex.left p.west = b.profile.src := k.1
    have t : Runs Letter.profile ⟨b.profile.dst, Vertex.right p.east⟩ w := k.2
    have r : b.profile = _ := profile_symbol b.sym
    have u : ∀ {i j h}, slot b.sym ≠ Slot.join i j h := by
      cases b.sym with
      | var i => exact n i
      | key k => cases k <;> nofun

    rw [r] at s t
    generalize slot b.sym = c at r s t u
    cases c with
    | join => exact (u rfl).elim
    | arrow | east => contradiction
    | west i q =>
      cases s
      obtain ⟨l, g, e, acc, rfl, hg, he, h0, hs, hf⟩ := after_word q p.east w t [b]
      let d : Fin l.n ⊕ Bool → Letter x.underlying := Sum.elim g (fun k => cond k e b)
      let a j := d ((p.slotEquiv l).symm j)
      have ad (i) : a (p.slotEquiv l i) = d i :=
        congrArg d ((p.slotEquiv l).symm_apply_apply _)
      refine ⟨l,a,acc, ?_, by rw [ad]; exact h0,
        fun j => by rw [ad]; exact hs j, by rw [ad]; exact hf⟩
      intro i
      obtain ⟨i, rfl⟩ := (p.slotEquiv l).surjective i
      rw [ad]
      rcases i with i|(_|_)
      · rw [p.color_gap]
        exact hg i
      · rw [p.color_west]
        exact r
      · rw [p.color_east]
        exact he

private theorem wordVars_append (l m : Word x.underlying) :
    wordVars (l ++ m) = wordVars l + wordVars m := by
  simp [wordVars]

theorem wordVars_row_one {z : d.Slot}
    (t : x ⟶ ActiveCat.mk ctx⟦z⟧) :
    wordVars (rowWord t (0 : Fin 1)) = Finset.univ.val := by
  classical
  refine Multiset.ext.mpr fun i => ?_
  let r : Symbol x.underlying → ℤ
    | .var j _ => if i = j then 1 else 0
    | .key _ => 0
  have cost (w : Word x.underlying) :
      ((wordVars w).count i : ℤ) = weight r w := by
    induction w with
    | nil => simp [wordVars]
    | cons a w ih =>
      erw [wordVars_append [a] w, Multiset.count_add, Nat.cast_add, ih, weight_cons]
      congr 1
      rcases a with ⟨(⟨j,_⟩|_),_⟩
      · simp [wordVars, Multiset.count_singleton, r]
      · simp [wordVars, r]
  have mem : i ∈ (t.underlying.term (0 : Fin 1)).support := by
    obtain ⟨j, hj⟩ := (TermContext.active_iff _).mp t.active i
    cases (Subsingleton.elim (α := Fin 1) j 0).symm
    exact hj
  have k := (t.underlying.term (0 : Fin 1)).linear r WordGrammar.zero
  simp only [Fintype.sum_unique] at k
  have eq : weight r (rowWord t (0 : Fin 1)) = 1 := k.trans (by simp [r, mem])
  rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)]
  exact_mod_cast (cost _).trans eq

private theorem telescope {M : Type u'} [AddCommMonoid M] [IsCancelAdd M]
    {n : ℕ} (a : Fin (n+1) → M) (b : Fin n → M)
    (h : ∀ i, a i.castSucc + b i = a i.succ) :
    a 0 + ∑ i, b i = a (Fin.last n) := by
  have e : ∑ i : Fin n, a i.castSucc + a (Fin.last n) =
      a 0 + ∑ i : Fin n, a i.succ :=
    (Fin.sum_univ_castSucc a).symm.trans (Fin.sum_univ_succ a)
  apply add_left_cancel
  refine Eq.trans ?_ e.symm
  rw [add_left_comm, ← Finset.sum_add_distrib]
  simp_rw [h]

private theorem carry (l : VertexString d.Node) (a : (p.twoSidedBar.obj l).underlying.Pos →
      Letter x.underlying)
    (acc : l.Pos → Word x.underlying)
    (h0 : acc 0 = [a (p.slotEquiv l (.inr false))])
    (hs : ∀ j : Fin l.n, acc j.castSucc ++ [a (p.slotEquiv l (.inl j))] = acc j.succ) :
    ∑ j, wordVars [a j] =
      wordVars (acc l.top ++ [a (p.slotEquiv l (.inr true))]) := by
  rw [← Equiv.sum_comp (p.slotEquiv l), Fintype.sum_sum_type, Fintype.sum_bool, wordVars_append,
    add_comm (wordVars _) (wordVars _), ← add_assoc]
  congr 1
  rw [add_comm, ← h0]
  exact telescope (fun i => wordVars (acc i)) _ fun j =>
    (wordVars_append _ _).symm.trans (congrArg wordVars (hs j))

theorem atomic_factorization (n : HasNoJoin x.underlying) (t : x ⟶ p.joinContext h) :
    ∃ (l : VertexString d.Node) (f : x ⟶ p.twoSidedBar.obj l),
      Atomic f ∧ f ≫ p.joinMap h l = t := by
  obtain ⟨l, a, acc, k, h0, hs, hf⟩ := exists_bar_factorization n p _ (row_runs t (0 : Fin 1)).runs
  let v : WordTerm.Tuple x.underlying (p.twoSidedBar.obj l).underlying :=
    fun i => ofPath [a i] (by rw [← k]; exact Runs.one _)
  have amount : WordTerm.occurrences v = Finset.univ.val := by
    have b := carry l a acc h0 hs
    rw [hf] at b
    exact b.trans (wordVars_row_one t)
  have r : ∀ i, rowWord (WordTerm.activeMap v amount) i = [a i] := fun i => rfl
  generalize (WordTerm.activeMap v amount) = f at r
  refine ⟨l, f, fun i => by rw [r]; rfl, row_ext ?_⟩
  have kw (i : l.Pos) : p.westWord f i = acc i := by
    induction i using Fin.induction with
    | zero => rw [h0, west_zero, r]
    | succ i ih => rw [p.west_step, r, ih, hs]
  intro i
  cases (Subsingleton.elim (α := Fin 1) i 0).symm
  rw [p.row_joinMap f h l.top, kw, east_top, r, hf]

end SplitSeam.Pair

end

end OAI.CategoryTheory.DG

import OAI.CategoryTheory.DG.SplitRestriction
import OAI.CategoryTheory.DG.SplitSeam

/-!
A bundle identifies edges with slots of a split seam and sends generators to paths. The induced
functor preserves cuts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe u v
open WordGrammar

namespace SplitSeam

variable {C : Type v} [WordGrammar C]

structure Bundle (d : SplitSeam.{u}) (p : C → TermContext d.Slot) where
  edge (c : C) : Edge c ≃ (p c).Pos
  vertex : WordGrammar.Vertex C → d.Vertex
  key : WordGrammar.Key C → List d.Key
  arcs (c e) : ((p c).color (edge c e)).endpoints = (arc e).map vertex
  paths (a) : Runs (fun k => k.slot.endpoints) ((path a).map vertex) (key a)

namespace Bundle

variable {d : SplitSeam.{u}} {p : C → TermContext d.Slot} (b : d.Bundle p)
variable {x y z : TermContext C}

def place (i : x.Pos) (e : Edge (x.color i)) : (x.blocks p).Pos :=
  x.blocksEquiv p ⟨i, b.edge _ e⟩

def mapSymbol : Symbol x → Word (x.blocks p)
  | .var i e => [.var (b.place i e) ()]
  | .key a => (b.key a).map Letter.key

theorem runs_mapSymbol (s : Symbol x) :
    Runs Letter.profile (s.profile.map b.vertex) (b.mapSymbol s) := by
  cases s with
  | var i e =>
    have h := Runs.one (profile := @Letter.profile _ _ (x.blocks p)) (.var (b.place i e) ())
    change Runs _ ((x.blocks p).color (b.place i e)).endpoints _ at h
    rw [place, x.color_block, b.arcs] at h
    exact h
  | key a =>
    exact (Runs.map_iff (form := @Letter.profile _ _ (x.blocks p))
      (fun k : d.Key => @Letter.key _ _ (x.blocks p) k)
      (profile := fun k : d.Key => k.slot.endpoints) (fun _ => rfl) _ _).2 (b.paths a)

def mapWord (l : Word x) : Word (x.blocks p) :=
  l.flatMap fun i => b.mapSymbol i.sym

theorem runs_mapWord (l : Word x) {a : DirectedEdge (WordGrammar.Vertex C)}
    (h : Runs Letter.profile a l) :
    Runs Letter.profile (a.map b.vertex) (b.mapWord l) := by
  induction l generalizing a with
  | nil => exact congrArg b.vertex h
  | cons i l ih =>
    rcases a with ⟨s, t⟩
    cases (show s = _ from h.1).symm
    exact (b.runs_mapSymbol i.sym).append (ih h.2)

def line (f : x ⟶ y) (j : (y.blocks p).Pos) : Word (x.blocks p) :=
  let ij := (y.blocksEquiv p).symm j
  b.mapWord ((f.term ij.1).word ((b.edge _).symm ij.2))

theorem line_place (f : x ⟶ y) (i e) :
    b.line f (b.place i e) = b.mapWord ((f.term i).word e) := by
  rw [line, place, Equiv.symm_apply_apply]
  simp only [Equiv.symm_apply_apply]

theorem by_place {P : (y.blocks p).Pos → Prop}
    (h : ∀ i e, P (b.place i e)) (j) : P j := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (y.blocksEquiv p).surjective j
  obtain ⟨e, rfl⟩ := (b.edge _).surjective j
  exact h i e

theorem runs_line (f : x ⟶ y) :
    ∀ j, Runs Letter.profile ((y.blocks p).color j).endpoints (b.line f j) := by
  refine b.by_place fun i e => ?_
  rw [b.line_place, place, y.color_block, b.arcs]
  exact b.runs_mapWord _ ((f.term i).spans e).runs

def terms (f : x ⟶ y) : WordTerm.Tuple (x.blocks p) (y.blocks p) :=
  fun j => ofPath (b.line f j) (b.runs_line f j)

open Classical in
def slotWeight (k : (x.blocks p).Pos) : Symbol x → ℤ
  | .var i e => if b.place i e = k then 1 else 0
  | .key _ => 0

theorem count_wordVars (k : (x.blocks p).Pos) (l : Word x) :
    ((wordVars (b.mapWord l)).count k : ℤ) = weight (b.slotWeight k) l := by
  classical
  induction l with
  | nil => simp [mapWord,wordVars]
  | cons i l ih =>
    rw [weight_cons]
    have add (l m : Word (x.blocks p)) : wordVars (l++m) = wordVars l + wordVars m := by simp [wordVars]
    change ((wordVars (b.mapSymbol i.sym ++ b.mapWord l)).count k : ℤ) = _
    rw [add, Multiset.count_add, Int.natCast_add, ih]
    congr 1
    rcases i with ⟨(⟨i,e⟩|a),_⟩
    · simp [wordVars, mapSymbol, slotWeight, Letter.var, Multiset.count_singleton, eq_comm]
    · have h (m : List d.Key) :
          wordVars (x := x.blocks p) (m.map Letter.key) = 0 := by
        induction m with
        | nil => rfl
        | cons k m ih =>
          exact (add [.key k] _).trans (by rw [ih, add_zero]; rfl)
      simp [mapSymbol, slotWeight, h]

open Classical in
theorem sum_slotWeight (i : x.Pos) (e : Edge (x.color i)) (j : x.Pos) :
    ∑ e', b.slotWeight (b.place i e) (.var j e') = if j = i then (1 : ℤ) else 0 := by
  by_cases h : j = i
  · subst j
    simp [slotWeight, place]
  · simp [slotWeight, place, h]

theorem sum_by_place (g : (y.blocks p).Pos → ℤ) :
    ∑ k, g k = ∑ i, ∑ e, g (b.place i e) := by
  rw [← Equiv.sum_comp (y.blocksEquiv p) g, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    (Equiv.sum_comp (b.edge _) (fun j => g (y.blocksEquiv p ⟨i, j⟩))).symm

open Classical in
theorem count_total (f : x ⟶ y) (i : x.Pos) (e : Edge (x.color i)) :
    ((WordTerm.occurrences (b.terms f)).count (b.place i e) : ℤ) =
      if i ∈ live f then 1 else 0 := by
  let k := b.place i e
  have h₀ : (WordTerm.occurrences (b.terms f)).count k =
      ∑ j, (wordVars (b.line f j)).count k :=
    Multiset.count_sum (m := Finset.univ.val) (f := fun j => wordVars (b.line f j))
  have h₁ (j : y.Pos) :
      ∑ e', ((wordVars (b.line f (b.place j e'))).count k : ℤ) =
      if i ∈ (f.term j).support then 1 else 0 := by
    simp_rw [line_place, b.count_wordVars]
    rw [(f.term j).linear (b.slotWeight k) WordGrammar.zero]
    unfold k
    simp_rw [sum_slotWeight]
    rw [Finset.sum_ite_eq']
  rw [h₀, Nat.cast_sum, b.sum_by_place]
  simp_rw [h₁]
  split
  next h =>
    obtain ⟨j, hj⟩ := h
    change y.Pos at j
    have hi : i ∈ (f.term j).support := (TermContext.slotMap_some_iff f i j).mp hj
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), ite_eq_left hi]
    exact fun j' _ ne => ite_eq_right fun hi' => ne (f.apart hi' hi)
  next h =>
    exact Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun hi => h ⟨j, (TermContext.slotMap_some_iff f i j).mpr hi⟩

def arrow (f : x ⟶ y) : x.blocks p ⟶ y.blocks p :=
  WordTerm.compile (b.terms f) <|
    Multiset.nodup_iff_count_le_one.mpr (b.by_place fun i e => by
      have h := b.count_total f i e
      split at h <;> omega)

theorem live_arrow (f : x ⟶ y) (i e) :
    b.place i e ∈ live (b.arrow f) ↔ i ∈ live f := by
  have iff : b.place i e ∈ live (b.arrow f) ↔
      b.place i e ∈ WordTerm.occurrences (b.terms f) :=
    (exists_congr fun j => TermContext.slotMap_some_iff _ _ j).trans <| by
      rw [WordTerm.occurrences_bind, Multiset.mem_bind]
      exact exists_congr fun j => (and_iff_right (Finset.mem_univ j)).symm
  rw [iff, ← Multiset.count_pos]
  have h := b.count_total f i e
  split at h
  · exact iff_of_true (by omega) (by assumption)
  · exact iff_of_false (by omega) (by assumption)

theorem arrow_place (f : x ⟶ y) (i e) :
    ((b.arrow f).term (b.place i e)).word () = b.mapWord ((f.term i).word e) :=
  b.line_place f i e

theorem expand_mapSymbol (f : x ⟶ y) (s : Symbol y) :
    expand (Expr.write (b.arrow f).term) (b.mapSymbol s) = b.mapWord (Expr.write f.term s) := by
  cases s with
  | var i e =>
    rw [mapSymbol, Letter.var, expand_atom]
    exact b.arrow_place f i e
  | key a =>
    have h (l : List d.Key) :
        expand (Expr.write (b.arrow f).term) (l.map Letter.key) = l.map Letter.key := by
      induction l with
      | nil => rfl
      | cons _ _ ih =>
        simp [expand, expandOne, Letter.key, Expr.write] at ih ⊢
        assumption
    simpa [mapWord, mapSymbol, Expr.write, Letter.key] using h (b.key a)

theorem expand_mapWord (f : x ⟶ y) (l : Word y) :
    expand (Expr.write (b.arrow f).term) (b.mapWord l) =
      b.mapWord (expand (Expr.write f.term) l) := by
  simp only [expand, mapWord, List.flatMap_assoc, List.flatMap_map, expandOne, Letter.inside_sym]
  congr 1
  funext
  exact b.expand_mapSymbol f _

def functor : TermContext C ⥤ TermContext d.Slot where
  obj x := x.blocks p
  map := b.arrow
  map_id x := ext_arrow <| b.by_place fun i e =>
    (b.arrow_place (𝟙 x) i e).trans (by rfl)
  map_comp f g := ext_arrow <| b.by_place fun i e => by
    rw [b.arrow_place]
    change _ = expand _ _
    rw [b.arrow_place, b.expand_mapWord]
    rfl

private theorem asVar_word {z : TermContext d.Slot} (j) (c) (h) :
    (z.asVar j c h).word () = [.var j ()] := by subst c; rfl

theorem projects (f : x ⟶ y) (hf : Projects f) :
    Projects (b.arrow f) := by
  rcases hf with ⟨r, hr⟩
  have h := TermContext.projects_select _ (x.blocksPre_strict p r hr) (x.blocksPre_color p r)
  convert h using 1
  refine ext_arrow (b.by_place fun i e => ?_)
  rw [b.arrow_place]
  refine Eq.trans (b := [.var (b.place (r i) e) ()]) (by rfl) ?_
  exact Eq.symm ((asVar_word (x.blocksPre p r (b.place i e)) _ (x.blocksPre_color p r _)).trans
    (congrArg (fun j => [@Letter.var _ _ (x.blocks p) j ()])
      (x.blocksPre_equiv p r i (b.edge _ e))))

theorem preservesCuts : PreservesCuts b.functor where
  active {x y f} hf := by
    suffices ∀ j, j ∈ live (b.arrow f) from this
    exact b.by_place fun i e => (b.live_arrow ..).2 (hf i)
  blank x h := ⟨fun i => h.false (((x.blocksEquiv p).symm i).1)⟩
  projects h := b.projects _ h
  cuts {x y z f g} k := by
    change Cuts (b.arrow f) (b.arrow g)
    refine ⟨b.projects _ k.fst, b.projects _ k.snd, Set.ext ?_⟩
    refine b.by_place (y := x) ?_
    intro i e
    set_option backward.isDefEq.respectTransparency false in erw [Set.mem_compl_iff, b.live_arrow, b.live_arrow, k.compl, Set.mem_compl_iff]

end Bundle

structure Pair (d : SplitSeam.{u}) where
  west : d.West
  east : d.East
  opens : d.Closed → d.canJoin west east

namespace Pair
variable {d : SplitSeam.{u}} (p : Pair d)
open Slot

def block : d.toSeam.Color → TermContext d.Slot
  | .arrow a b => ctx⟦arrow a b⟧
  | .bimodule a b => ctx⟦Slot.west p.west b, Slot.east p.east a⟧
  | .join h => ctx⟦Slot.join _ _ (p.opens h)⟧

def vertex : d.toSeam.BoundaryVertex → d.Vertex
  | .node a => .node a
  | .left => .left p.west
  | .right => .right p.east

private def one : Unit ≃ Fin 1 :=
  ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩

private def two : Bool ≃ Fin 2 :=
  ⟨fun e => cond e 1 0, Fin.cases false (fun _ => true),
    by rintro (_|_) <;> rfl,
    Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))⟩

def edge : (c : d.toSeam.Color) → Edge c ≃ (p.block c).Pos
  | .arrow .. => one
  | .bimodule .. => two
  | .join .. => one

def bundle : d.Bundle p.block where
  edge := p.edge
  vertex := p.vertex
  key k := [.act k.name]
  arcs c e := by cases c <;> cases e <;> rfl
  paths _ := ⟨rfl, rfl⟩

abbrev functor := p.bundle.functor

theorem preservesCuts : PreservesCuts p.functor := p.bundle.preservesCuts

theorem close (a : d.Node) (h : d.Closed) :
    p.preservesCuts.activeCat.map (Seam.close a h) = join a (p.opens h) := by
  apply ActiveCat.Hom.ext
  apply ext_arrow
  exact Fin.cases (by rfl) (fun i => Fin.elim0 i)

end Pair
end SplitSeam

end

end OAI.CategoryTheory.DG

/-! Naturality of `SplitSeam` bundle across rename (`WordMap`). -/

namespace OAI.CategoryTheory.DG.SplitSeam

noncomputable section

open WordGrammar Function _root_.CategoryTheory

universe u u' v v'

private lemma sameCtx {α : Type u} {x y : TermContext α}
    (l : x.len = y.len)
    (h : ∀ i j, (i : x.Pos).val = (j : y.Pos).val → x.color i = y.color j) :
    x = y := by
  rcases x with ⟨_, _⟩
  rcases y with ⟨_, _⟩
  cases l
  exact TermContext.ext rfl (heq_of_eq (funext fun i => h i i rfl))

private lemma index_same {m : ℕ} {s t : Fin m → ℕ}
    (h : s = t) (i : Fin m) {a : Fin (s i)} {b : Fin (t i)}
    (e : a.val = b.val) :
    (TermContext.Blocks.equiv s ⟨i, a⟩).val =
      (TermContext.Blocks.equiv t ⟨i, b⟩).val := by
  subst t
  cases Fin.ext e
  rfl

section
variable {d : SplitSeam.{v}} {x : TermContext d.Slot}

def letterCode : Letter x → ℕ ⊕ d.Key
  | ⟨.var i _, _⟩ => .inl i.val
  | ⟨.key k, _⟩ => .inr k

lemma letterCode_injective : Injective (letterCode (x := x)) := by
  rintro ⟨(⟨i,e⟩|k),_⟩ ⟨(⟨i',e'⟩|k'),_⟩ h
  · cases Fin.ext (Sum.inl.inj h)
    rfl
  · cases h
  · cases h
  · cases Sum.inr.inj h
    rfl

lemma letterCode_ext {x' y y' : TermContext d.Slot} {f : x ⟶ y} {g : x' ⟶ y'}
    (a : x = x') (b : y = y')
    (h : ∀ i j, (i : y.Pos).val = (j : y'.Pos).val →
      ((f.term i).word ()).map letterCode = ((g.term j).word ()).map letterCode) :
    f = eqToHom a ≫ g ≫ eqToHom b.symm := by
  subst x' y'
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ext_arrow fun i => List.map_injective_iff.mpr letterCode_injective (h i i rfl)

end

namespace Bundle

variable {C : Type u} {C' : Type u'} [WordGrammar C] [WordGrammar C']
    {d : SplitSeam.{v}} {d' : SplitSeam.{v'}}
    {p : C → TermContext d.Slot} {p' : C' → TermContext d'.Slot}
    {f : C → C'} {g : d.Slot → d'.Slot}

structure Compatible (b : d.Bundle p) (b' : d'.Bundle p') (r : WordMap f) (s : WordMap g) :
    Prop where
  len (c : C) : (p c).len = (p' (f c)).len
  pos (c e) : (b.edge c e).val = (b'.edge _ (r.edge c e)).val
  color (c e) : g ((p c).color (b.edge c e)) =
    (p' (f c)).color (b'.edge _ (r.edge c e))
  key (k : WordGrammar.Key C) : (b.key k).map s.key = b'.key (r.key k)

namespace Compatible

variable {b : d.Bundle p} {b' : d'.Bundle p'} {r : WordMap f} {s : WordMap g}
    (h : Compatible b b' r s) {x y : TermContext C}

include h

private lemma lengths (x : TermContext C) :
    (fun i => (p (x.color i)).len) = fun i => (p' ((x.post f).color i)).len :=
  funext fun i => h.len (x.color i)

lemma offset (i : x.Pos) (e : Edge (x.color i)) :
    (b.place i e).val =
      (b'.place (x := x.post f) i (r.edge _ e)).val :=
  index_same (h.lengths x) i (h.pos _ e)

lemma ctx (x : TermContext C) :
    (x.blocks p).post g = (x.post f).blocks p' := by
  refine sameCtx (congrArg TermContext.Blocks.total (h.lengths x)) ?_
  refine b.by_place fun i e j v => ?_
  cases Fin.ext (v.symm.trans (h.offset i e))
  simp only [TermContext.post_color, place]
  erw [TermContext.color_block, TermContext.color_block]
  exact h.color _ e

lemma letterCode_mapSymbol (a : Symbol x) :
    ((b.mapSymbol a).map s.letter).map letterCode =
      (b'.mapSymbol (r.symbol a)).map letterCode := by
  cases a with
  | var i e =>
    exact congrArg (fun n => [Sum.inl n]) (h.offset i e)
  | key k =>
    simp only [mapSymbol, WordMap.symbol, ← h.key, List.map_map]
    rfl

lemma letterCode_mapWord (l : Word x) :
    ((b.mapWord l).map s.letter).map letterCode =
      (b'.mapWord (l.map r.letter)).map letterCode := by
  simp only [mapWord, List.map_flatMap, List.flatMap_map]
  exact congrArg (fun m => l.flatMap m) (funext fun _ => h.letterCode_mapSymbol _)

lemma raw :
    b.functor ⋙ s.rename.raw = r.rename.raw ⋙ b'.functor := by
  refine CategoryTheory.Functor.ext h.ctx ?_
  intro x y t
  refine letterCode_ext (h.ctx x) (h.ctx y) (b.by_place ?_)
  intro i e j v
  cases Fin.ext (v.symm.trans (h.offset i e))
  change (( ((b.arrow t).term _).word () ).map s.letter).map letterCode =
    (((b'.arrow (r.rename.raw.map t)).term _).word ()).map letterCode
  erw [b.arrow_place, b'.arrow_place]
  erw [r.expr_word]
  exact h.letterCode_mapWord _

lemma square :
    b.functor ⋙ s.rename.functor = r.rename.functor ⋙ b'.functor := by
  simp only [SubstitutionMap.functor, TermContext.normalization_eq_id, Functor.comp_id]
  exact h.raw

end Compatible
end Bundle

namespace Change

variable {d : SplitSeam.{u}} {e : SplitSeam.{u'}}
    (f : d.Change e) (k : d.Pair)
    (a : e.Closed → e.canJoin (f.west k.west) (f.east k.east))

abbrev pair : e.Pair :=
  ⟨f.west k.west, f.east k.east, a⟩

lemma pairCompatible :
    k.bundle.Compatible (f.pair k a).bundle f.toChange.wordMap f.wordMap where
  len c := by cases c <;> rfl
  pos c _ := by cases c <;> rfl
  color c i := by cases c <;> cases i <;> rfl
  key _ := rfl

lemma pairSquare :
    k.functor ⋙ f.wordMap.rename.functor =
      f.toChange.wordMap.rename.functor ⋙ (f.pair k a).functor :=
  (f.pairCompatible k a).square

end Change

end

end OAI.CategoryTheory.DG.SplitSeam

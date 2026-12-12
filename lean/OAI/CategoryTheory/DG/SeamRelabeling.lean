import OAI.CategoryTheory.DG.CyclicBarStrings

/-!
Relabeling a seam intertwines its bar diagrams by a natural identification of the individual slots.
-/

/-! ## Transpose -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v u u'

namespace VertexString

variable {V : Type u} {W : Type u'}

def mapNode (f : V → W) : VertexString V ⥤ VertexString W where
  obj l := ⟨l.n, f ∘ l.color⟩
  map k := ⟨k.atPos, k.mono, fun i => congrArg f (k.preservesColor i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end VertexString

namespace WordMap
open WordGrammar

variable {C : Type u} {D : Type u'} [WordGrammar C] [WordGrammar D]
  {p : C → D} (r : WordMap p)
  {x y : TermContext C} {c : C}

def wordTerm (t : WordTerm x c) : WordTerm (x.post p) (p c) where
  vars := t.vars
  word e := (t.word ((r.edge _).symm e)).map r.letter
  spans e := by
    convert r.spans (t.spans ((r.edge _).symm e)) using 1
    rw [← r.edge_arc, Equiv.apply_symm_apply]
  linear w hw := by
    simp_rw [weight_map (fun s => w (r.symbol s)) w r.letter (fun _ => rfl)]
    rw [Equiv.sum_comp (r.edge _).symm
      (fun e => weight (fun s => w (r.symbol s)) (t.word e)), t.linear _ (r.preservesCharge hw)]
    congr 2
    funext i
    exact Equiv.sum_comp (r.edge _) (fun e => w (.var i e))

lemma wordTerm_var (i : x.Pos) : r.wordTerm (.var x i) = .var (x.post p) i :=
  congrArg WordTerm.ofExpr (r.rename.variable_eq _ _)

lemma wordTerm_asVar (i : x.Pos) (h : x.color i = c) :
    r.wordTerm (.asVar x i c h) = .asVar (x.post p) i _ (congrArg p h) := by
  cases h
  exact r.wordTerm_var i

lemma wordTerm_pullback (t : WordTerm y c) (g : x ⟶ y) :
    r.wordTerm (t.pullback g) = (r.wordTerm t).pullback (r.rename.raw.map g) := by
  refine WordTerm.ext rfl (funext fun e => ?_)
  simp only [wordTerm, WordTerm.pullback, WordTerm.sub_word, WordTerm.expandSymbol_terms]
  exact r.map_expand _ _

end WordMap

namespace TermContext

lemma select_id_eq {C : Type u} [SubstitutionSystem.{v} C] {n : ℕ} {f g : Fin n → C}
    (h : (mk n f) = mk n g) (hc) :
    (mk n f).select (mk n g) id Function.injective_id hc = eqToHom h := by
  cases h
  rfl

end TermContext

namespace Seam.Change
open VertexString
open Color

variable {s : Seam.{u}} {t : Seam.{u'}} (f : s.Change t)
  {l m : VertexString s.Node} {x y : TermContext s.Color} {p q r : s.Node}

/-- `VertexString`-map of a `Seam` change. -/
abbrev relabelStrings : VertexString s.Node ⥤ VertexString t.Node := VertexString.mapNode f.node

lemma wordTerm_stack (a : WordTerm x (arrow p q)) (b : WordTerm x (arrow q r)) :
    f.wordMap.wordTerm (a.stack b) =
      WordTerm.stack (p := f.node p) (q := f.node q) (r := f.node r) (f.wordMap.wordTerm a)
        (f.wordMap.wordTerm b) := by
  refine WordTerm.ext rfl (funext fun e => ?_)
  exact List.map_append

lemma wordTerm_left (a : WordTerm x (arrow p q)) (b : WordTerm x (bimodule q r)) :
    f.wordMap.wordTerm (a.left b) =
      WordTerm.left (p := f.node p) (q := f.node q) (r := f.node r) (f.wordMap.wordTerm a)
        (f.wordMap.wordTerm b) := by
  refine WordTerm.ext rfl (funext fun e => ?_)
  cases e
  · rfl
  · exact List.map_append

lemma wordTerm_right (a : WordTerm x (bimodule p q)) (b : WordTerm x (arrow q r)) :
    f.wordMap.wordTerm (a.right b) =
      WordTerm.right (p := f.node p) (q := f.node q) (r := f.node r) (f.wordMap.wordTerm a)
        (f.wordMap.wordTerm b) := by
  refine WordTerm.ext rfl (funext fun e => ?_)
  cases e
  · exact List.map_append
  · rfl

lemma wordTerm_close (a : WordTerm x (bimodule p p)) (h : s.Closed) :
    f.wordMap.wordTerm (a.close h) = WordTerm.close (p := f.node p) (f.wordMap.wordTerm a)
      (f.closed h) :=
  WordTerm.ext rfl (funext fun _ => List.map_append)

def barTerms (P : BarTerms x l) : BarTerms (x.post f.color) (f.relabelStrings.obj l) where
  run i j h := f.wordMap.wordTerm (P.run i j h)
  back i j := f.wordMap.wordTerm (P.back i j)
  unit i := by erw [P.unit]; rfl
  stack i j k h g := (f.wordTerm_stack _ _).symm.trans (congrArg _ (P.stack i j k h g))
  left i j k h := (f.wordTerm_left _ _).symm.trans (congrArg _ (P.left i j k h))
  right i j k h := (f.wordTerm_right _ _).symm.trans (congrArg _ (P.right i j k h))

lemma barTerms_along (P : BarTerms x l) (k : l ⟶ m) :
    f.barTerms (P.along k) = (f.barTerms P).along (f.relabelStrings.map k) := by
  induction k using VertexString.selection
  rfl

lemma barTerms_pullback (P : BarTerms y l) (g : x ⟶ y) :
    f.barTerms (P.pullback g) = (f.barTerms P).pullback (f.wordMap.rename.raw.map g) := by
  apply BarTerms.ext <;> funext <;> exact f.wordMap.wordTerm_pullback _ _

lemma wordTerm_close_barTerms (P : BarTerms x l) (h : s.Closed) :
    f.wordMap.wordTerm (P.close h) = (f.barTerms P).close (f.closed h) :=
  f.wordTerm_close _ _

variable (l) in
lemma row_color (i : l.Pos) :
    f.color (l.barContext.color i) = (f.relabelStrings.obj l).barContext.color i := by
  induction i using Fin.lastCases with
  | last => exact (congrArg f.color l.barContext_top).trans (f.relabelStrings.obj l).barContext_top.symm
  | cast i => exact (congrArg f.color (l.barContext_gap i)).trans ((f.relabelStrings.obj l).barContext_gap i).symm

section
variable (l)

def rawBarMap : f.wordMap.rename.raw.obj l.barContext ⟶ (f.relabelStrings.obj l).barContext :=
  TermContext.select _ _ id Function.injective_id (f.row_color l)

lemma core_rawBarMap :
    (f.relabelStrings.obj l).universalTerms.pullback (f.rawBarMap l) =
      f.barTerms l.universalTerms := by
  apply BarTerms.unique
  · intro i
    change ((f.relabelStrings.obj l).universalTerms.edgeTerm i).pullback _ =
      f.wordMap.wordTerm (l.universalTerms.edgeTerm i)
    erw [VertexString.edgeTerm_universalTerms, VertexString.edgeTerm_universalTerms,
        WordTerm.pullback_asVar, WordMap.wordTerm_asVar,
      rawBarMap, WordTerm.terms_select, WordTerm.asVar_eq, WordTerm.asVar_eq, WordTerm.castColor_trans]
    rfl
  · change (f.relabelStrings.obj l).universalTerms.last.pullback _ =
      f.wordMap.wordTerm l.universalTerms.last
    erw [VertexString.last_universalTerms, VertexString.last_universalTerms,
        WordTerm.pullback_asVar, WordMap.wordTerm_asVar,
      rawBarMap, WordTerm.terms_select, WordTerm.asVar_eq, WordTerm.asVar_eq, WordTerm.castColor_trans]
    rfl

lemma rawBarMap_end : f.wordMap.rename.raw.obj l.barContext = (f.relabelStrings.obj l).barContext :=
  congrArg (TermContext.mk _) (funext (f.row_color l))

lemma rawBarMap_eq : f.rawBarMap l = eqToHom (f.rawBarMap_end l) :=
  TermContext.select_id_eq (f.rawBarMap_end l) _

end

lemma rawBarMap_barMap (k : l ⟶ m) :
    f.wordMap.rename.raw.map (VertexString.barMap k).underlying ≫ f.rawBarMap m =
    f.rawBarMap l ≫ (VertexString.barMap (f.relabelStrings.map k)).underlying := by
  apply VertexString.universalTerms_ext
  rw [BarTerms.pullback_comp, BarTerms.pullback_comp, VertexString.universalTerms_barMap,
      BarTerms.along_pullback, f.core_rawBarMap,
    f.core_rawBarMap]
  erw [← f.barTerms_pullback, VertexString.universalTerms_barMap, f.barTerms_along]
  rfl

lemma rawBarMap_cycle (l : VertexString s.Node) (h : s.Closed) :
    f.wordMap.rename.raw.map (l.cycle h).underlying ≫
      (f.wordMap.rename.raw.obj ctx⟦join h⟧).toNormalized =
    f.rawBarMap l ≫ ((f.relabelStrings.obj l).cycle (f.closed h)).underlying := by
  apply WordTerm.arrow_ext
  intro i
  cases i using Fin.cases with
  | succ i => exact Fin.elim0 i
  | zero =>
    erw [WordTerm.terms_comp]
    erw [WordTerm.terms_comp (f.rawBarMap l)]
    change (WordTerm.var (f.wordMap.rename.raw.obj ctx⟦join h⟧) (0 : Fin 1)).pullback
      (f.wordMap.rename.raw.map (l.cycle h).underlying) =
      ((f.relabelStrings.obj l).universalTerms.close (f.closed h)).pullback _
    erw [WordTerm.pullback_var, BarTerms.pullback_close, f.core_rawBarMap]
    exact f.wordTerm_close_barTerms l.universalTerms h

section
variable (l)

def barComparison :
    f.wordMap.rename.functor.obj l.barContext ⟶ (f.relabelStrings.obj l).barContext :=
  TermContext.select _ _ id Function.injective_id fun i =>
    ((l.barContext.post f.color).normalize_color i).trans (f.row_color l i)

lemma barComparison_end :
    f.wordMap.rename.functor.obj l.barContext = (f.relabelStrings.obj l).barContext :=
  TermContext.normalize_eq _ |>.trans (f.rawBarMap_end l)

lemma barComparison_eq : f.barComparison l = eqToHom (f.barComparison_end l) :=
  TermContext.select_id_eq (f.barComparison_end l) _

lemma emit_barComparison :
    (f.wordMap.rename.raw.obj l.barContext).toNormalized ≫ f.barComparison l = f.rawBarMap l := by
  rw [barComparison_eq, rawBarMap_eq, TermContext.toNormalized_eq]
  exact eqToHom_trans _ _

lemma fromNormalized_rawBarMap :
    (f.wordMap.rename.raw.obj l.barContext).fromNormalized ≫ f.rawBarMap l = f.barComparison l := by
  rw [barComparison_eq, rawBarMap_eq, TermContext.fromNormalized_eq]
  exact eqToHom_trans _ _

end

lemma barComparison_barMap (k : l ⟶ m) :
    f.wordMap.rename.functor.map (VertexString.barMap k).underlying ≫ f.barComparison m =
    f.barComparison l ≫ (VertexString.barMap (f.relabelStrings.map k)).underlying := by
  change (TermContext.fromNormalized _ ≫ f.wordMap.rename.raw.map
      (VertexString.barMap k).underlying ≫ TermContext.toNormalized _) ≫ _ = _
  erw [Category.assoc, Category.assoc, emit_barComparison, rawBarMap_barMap, ← Category.assoc,
      fromNormalized_rawBarMap]
  rfl

end Seam.Change

end

end OAI.CategoryTheory.DG

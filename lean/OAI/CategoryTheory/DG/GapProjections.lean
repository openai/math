import OAI.CategoryTheory.DG.PathColors

/-!
A label-preserving embedding of gaps induces a projection of edge and bar contexts.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

namespace VertexString

variable {V W : Type}
variable {x y z x' y' : VertexString V}

/-- Gap subset. -/
structure GapEmbedding (x y : VertexString V) where
  gap : y.Gap → x.Gap
  strict : StrictMono gap
  colors (i : y.Gap) :
    x.color (gap i).castSucc = y.color i.castSucc ∧
    x.color (gap i).succ = y.color i.succ

namespace GapEmbedding

theorem ext {f g : GapEmbedding x y} (h : ∀ i, f.gap i = g.gap i) : f = g := by
  cases f; cases g; cases funext h; rfl

abbrev refl (x : VertexString V) : GapEmbedding x x :=
  ⟨id, strictMono_id, fun _ => ⟨rfl, rfl⟩⟩

def comp (f : GapEmbedding x y) (g : GapEmbedding y z) : GapEmbedding x z :=
  ⟨f.gap ∘ g.gap, f.strict.comp g.strict, fun i =>
    ⟨(f.colors _).1.trans (g.colors i).1, (f.colors _).2.trans (g.colors i).2⟩⟩

def relabel (j : V → W) (f : GapEmbedding x y) :
    GapEmbedding (x.relabel j) (y.relabel j) :=
  ⟨f.gap, f.strict, fun i => ⟨congrArg j (f.colors i).1, congrArg j (f.colors i).2⟩⟩

/-- Compatible gap intervals in a square. -/
def Fits (f : GapEmbedding x y) (f' : GapEmbedding x' y')
    (a : x ⟶ x') (b : y ⟶ y') : Prop :=
  ∀ i : y'.Gap, steps (a (f'.gap i).castSucc) (a (f'.gap i).succ) =
    (steps (b i.castSucc) (b i.succ)).map f.gap

/-- Additionally residual intervals at both ends agree. -/
structure FitsAll (f : GapEmbedding x y) (f' : GapEmbedding x' y')
    (a : x ⟶ x') (b : y ⟶ y') : Prop where
  fits : f.Fits f' a b
  first : steps (n := x.n) 0 (a 0) = (steps 0 (b 0)).map f.gap
  last : steps (a x'.top) x.top = (steps (b y'.top) y.top).map f.gap

def Ends (x y : VertexString V) : Prop :=
  x.color 0 = y.color 0 ∧ x.color x.top = y.color y.top

theorem Ends.trans (e : Ends x y) (f : Ends y z) : Ends x z :=
  ⟨e.1.trans f.1, e.2.trans f.2⟩

/-- Complementary sets of gaps. -/
def Split (f : GapEmbedding x y) (g : GapEmbedding x z) : Prop :=
  Set.range g.gap = (Set.range f.gap)ᶜ

section
open PathColor InputOrder

variable (f : GapEmbedding x y)

theorem color (i) : (gaps x).obj.color (f.gap i) = (gaps y).obj.color i :=
  congr (congrArg PathColor.of (f.colors i).1) (f.colors i).2

/-- Projection for chord contexts. -/
def project : (PathColor.edgeContext V).obj x ⟶ (PathColor.edgeContext V).obj y :=
  ⟨(gaps x).obj.select _ f.gap f.strict.injective f.color,
    InputOrder.proj (TermContext.projects_select _ f.strict f.color)⟩

theorem projects : Projects f.project :=
  TermContext.projects_select _ f.strict f.color

theorem project_order (i) : order (f.project.hom.term i) = [f.gap i] :=
  order_asVar _ (f.color i)

theorem project_live : live f.project = Set.range f.gap :=
  TermContext.select_live _ f.strict.injective f.color

theorem project_comp (g : GapEmbedding y z) :
    f.project ≫ g.project = (f.comp g).project :=
  ProjectionSubcategory.Mor.ext (TermContext.select_comp_select _ _ f.strict.injective
      g.strict.injective f.color g.color)

theorem project_nat (f' : GapEmbedding x' y') (a : x ⟶ x') (b : y ⟶ y')
    (e : f.Fits f' a b) :
    (PathColor.edgeContext V).map a ≫ f'.project =
      f.project ≫ (PathColor.edgeContext V).map b := PathColor.hom_ext fun i => by
  simp only [ProjectionSubcategory.comp_hom, TermContext.term_comp, order_sub, project_order,
    order_edgeContext, List.flatMap_singleton]
  rw [e]
  generalize steps _ _ = l
  induction l <;> simp [*]

theorem project_change (j : V → W) :
    (PathColor.change j).map f.project = (f.relabel j).project :=
  PathColor.hom_ext fun _ => by rw [change_order,project_order,project_order]; rfl

theorem project_cuts (g : GapEmbedding x z) (h : f.Split g) :
    Cuts f.project g.project := by
  refine ⟨f.projects, g.projects, ?_⟩
  rw [project_live, project_live]
  exact h

end

/-- Embedding extended over a last slot. -/
def full (f : GapEmbedding x y) : y.Pos → x.Pos :=
  Fin.lastCases x.top (fun i => (f.gap i).castSucc)

theorem full_top (f : GapEmbedding x y) : f.full y.top = x.top :=
  Fin.lastCases_last ..

theorem full_gap (f : GapEmbedding x y) (i : y.Gap) :
    f.full i.castSucc = (f.gap i).castSucc := Fin.lastCases_castSucc ..

theorem full_strict (f : GapEmbedding x y) : StrictMono f.full := by
  intro i j
  induction i using Fin.lastCases with
  | last => exact fun h => (h.not_ge (Fin.le_last j)).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => rw [full_gap,f.full_top]; exact fun _ => Fin.castSucc_lt_last _
    | cast j => rw [full_gap,full_gap]; exact fun h => f.strict (show i < j from h)

abbrev body (f : GapEmbedding x y) (i : y.Gap) : x.Pos :=
  (f.gap i).castSucc

theorem body_strict (f : GapEmbedding x y) : StrictMono f.body :=
  fun _ _ h => f.strict h

theorem full_range (f : GapEmbedding x y) :
    Set.range f.full = insert x.top (Set.range f.body) := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.lastCases
    · exact Or.inl f.full_top
    · exact Or.inr ⟨_, (f.full_gap _).symm⟩
  · rintro (rfl | ⟨j,rfl⟩)
    · exact ⟨_, f.full_top⟩
    · exact ⟨_, f.full_gap j⟩

theorem full_complement (f : GapEmbedding x y) (g : GapEmbedding x z) (h : f.Split g) :
    Set.range g.full = (Set.range f.body)ᶜ := by
  rw [full_range]
  change insert x.top (Set.range (Fin.castSucc ∘ g.gap)) =
    (Set.range (Fin.castSucc ∘ f.gap))ᶜ
  rw [Set.range_comp, Set.range_comp, h]
  ext i
  induction i using Fin.lastCases with
  | last =>
    exact iff_of_true (Or.inl rfl)
      (by rintro ⟨j, _, e⟩; exact (Fin.castSucc_lt_last j).ne e)
  | cast i =>
    rw [Set.mem_insert_iff, or_iff_right (Fin.castSucc_lt_last i).ne]
    simp

end GapEmbedding
namespace GapEmbedding

variable {s : Seam.{0}} {l m n l' m' : VertexString s.Node} (f : GapEmbedding l m)

abbrev edgeContext (l : VertexString s.Node) := ((PathColor.edgeContext _ ⋙ PathColor.seam s).obj l)

theorem full_color (e : Ends l m) (i : m.Pos) :
    l.barContext.color (f.full i) = m.barContext.color i := by
  induction i using Fin.lastCases with
  | last => rw [f.full_top,l.barContext_top,m.barContext_top,e.1,e.2]
  | cast i => rw [full_gap,l.barContext_gap,m.barContext_gap,(f.colors i).1,(f.colors i).2]

theorem body_color (i) : l.barContext.color (f.body i) = (edgeContext m).color i := by
  unfold body
  rw [l.barContext_gap, (f.colors i).1, (f.colors i).2]
  rfl

def toEdges : l.barContext ⟶ edgeContext m :=
  l.barContext.select _ f.body f.body_strict.injective f.body_color

def toBar (e : Ends l m) : l.barContext ⟶ m.barContext :=
  l.barContext.select _ f.full f.full_strict.injective (f.full_color e)

theorem barContext_cuts (g : GapEmbedding l n) (h : f.Split g) (e : Ends l n) :
    Cuts f.toEdges (g.toBar e) := by
  unfold toEdges toBar
  refine ⟨TermContext.projects_select _ f.body_strict _, TermContext.projects_select _ g.full_strict
      _, ?_⟩
  rw [TermContext.select_live, TermContext.select_live]
  exact full_complement f g h

theorem toBar_toBar (e : Ends l m) (g : GapEmbedding m n) (h : Ends m n) :
    f.toBar e ≫ g.toBar h = (f.comp g).toBar (e.trans h) := by
  unfold toBar
  rw [TermContext.select_comp_select]
  apply TermContext.select_congr
  intro i
  change n.Pos at i
  induction i using Fin.lastCases
  · rw [Function.comp_apply, g.full_top, f.full_top, (f.comp g).full_top]
  · rw [Function.comp_apply, full_gap, full_gap, full_gap]; rfl

theorem toBar_refl :
    (refl l).toBar ⟨rfl, rfl⟩ = 𝟙 _ := by
  unfold toBar
  rw [← TermContext.select_id]
  apply TermContext.select_congr
  intro i
  change l.Pos at i
  induction i using Fin.lastCases
  · exact (refl l).full_top
  · exact (refl l).full_gap _

theorem toBar_toEdges (e : Ends l m) (g : GapEmbedding m n) :
    f.toBar e ≫ g.toEdges = (f.comp g).toEdges := by
  unfold toBar toEdges
  rw [TermContext.select_comp_select]
  exact TermContext.select_congr (fun i => f.full_gap _)

private theorem seam_project :
    (PathColor.seam s).map f.project =
      (edgeContext l).select (edgeContext m) f.gap f.strict.injective
        (fun i => congrArg (PathColor.seamColor s) (f.color i)) :=
  (PathColor.seamWordMap s).rename.map_select
    (x := (PathColor.gaps l).obj) (y := (PathColor.gaps m).obj)
    f.gap f.strict.injective f.color

theorem toEdges_project (g : GapEmbedding m n) :
    f.toEdges ≫ (PathColor.seam s).map g.project = (f.comp g).toEdges := by
  unfold toEdges
  erw [seam_project, TermContext.select_comp_select]
  rfl

open WordGrammar

private def bit : (c : s.Color) → Edge c → Bool
  | .arrow .., _ => false
  | .bimodule .., b => b
  | .join .., _ => false

private theorem bit_cast {c d : s.Color} (e : c = d) (k : Edge c) :
    bit d (castEdge e k) = bit c k := by subst e;rfl

private theorem bit_inj (c : s.Color) : Function.Injective (bit c) := by
  cases c
  · rintro ⟨⟩ ⟨⟩ _; rfl
  · exact Function.injective_id
  · rintro ⟨⟩ ⟨⟩ _; rfl

private theorem select_letter {u v : TermContext s.Color} (r : v.Pos → u.Pos)
    (h c) (j : v.Pos) (d : Edge (v.color j)) (i : u.Pos)
    (k : Edge (u.color i)) (w : r j = i) (a : bit _ d = bit _ k) :
    ((u.select v r h c).term j).word d = [.var i k] := by
  subst w
  have key (i : u.Pos) (t : s.Color) (e : u.color i = t) (d : Edge t) :
      (u.asVar i t e).word d = [.var i (castEdge e.symm d)] := by subst e; rfl
  change (u.asVar (r j) _ (c j)).word _ = _
  have eq : castEdge (c j).symm d = k := bit_inj _ ((bit_cast ..).trans a)
  rw [key, eq]

theorem toEdges_word (i : m.Gap) :
    (f.toEdges.term i).word () = [l.gapLetter (f.gap i)] :=
  select_letter (u := l.barContext) (v := edgeContext m) f.body f.body_strict.injective f.body_color
    i () _ (l.gapEdge _) rfl
    (by unfold gapEdge; rw [bit_cast]; rfl)

theorem toBar_gap (e : Ends l m) (i : m.Gap) :
    ((f.toBar e).term i.castSucc).word (m.gapEdge i) =
      [l.gapLetter (f.gap i)] :=
  select_letter _ f.full_strict.injective (f.full_color e) _ _ _ _ (f.full_gap i)
    (by unfold gapEdge; rw [bit_cast, bit_cast]; rfl)

theorem toBar_top (e : Ends l m) (b) :
    ((f.toBar e).term m.top).word (m.endEdge b) =
      [l.endLetter b] :=
  select_letter _ f.full_strict.injective (f.full_color e) _ _ _ _ f.full_top
    (by unfold endEdge; rw [bit_cast, bit_cast]; rfl)

private def mapWord {u v : TermContext s.Color} (a : u ⟶ v) :
    Word v → Word u :=
  expand (Expr.write a.term)

private theorem mapWord_append {u v : TermContext s.Color} (a : u ⟶ v) (l r) :
    mapWord a (l ++ r) = mapWord a l ++ mapWord a r := List.flatMap_append

private theorem word_comp {u v w : TermContext s.Color} (a : u ⟶ v) (b : v ⟶ w) (i k) :
    ((a ≫ b).term i).word k = mapWord a ((b.term i).word k) := rfl

private theorem mapWord_var {u v : TermContext s.Color} (a : u ⟶ v) (i k) :
    mapWord a [.var i k] = (a.term i).word k :=
  expand_atom (Expr.write a.term) (.var i k)

private theorem mapWord_gap {u : TermContext s.Color} (a : u ⟶ l.barContext) (i : l.Gap) :
    mapWord a [l.gapLetter i] = (a.term i.castSucc).word (l.gapEdge i) :=
  mapWord_var ..

private theorem mapWord_top {u : TermContext s.Color} (a : u ⟶ l.barContext) (b) :
    mapWord a [l.endLetter b] = (a.term l.top).word (l.endEdge b) :=
  mapWord_var ..

theorem toEdges_nat (f' : GapEmbedding l' m') (a : l ⟶ l') (b : m ⟶ m')
    (h : f.Fits f' a b) :
    (barMap a).underlying ≫ f'.toEdges =
      f.toEdges ≫ (PathColor.edgeContext _ ⋙ PathColor.seam s).map b := by
  have lis (p : List m.Gap) :
      mapWord f.toEdges (p.map (fun j => .var j ())) = (p.map f.gap).map l.gapLetter := by
    induction p with
    | nil => rfl
    | cons j p ih =>
      erw [List.map_cons, ← List.singleton_append, mapWord_append, mapWord_var, toEdges_word, ih]
      rfl
  apply WordGrammar.hom_ext
  intro i
  funext k
  cases k
  erw [word_comp, toEdges_word, mapWord_gap, barContext_barMap_gap, word_comp, Functor.comp_map,
    PathColor.seam_word, PathColor.order_edgeContext, lis, h]

theorem toBar_nat (e : Ends l m) (f' : GapEmbedding l' m') (e' : Ends l' m')
    (a : l ⟶ l') (b : m ⟶ m') (h : f.FitsAll f' a b) :
    (barMap a).underlying ≫ f'.toBar e' = f.toBar e ≫ (barMap b).underlying := by
  have lis (p : List m.Gap) :
      mapWord (f.toBar e) (p.map m.gapLetter) = (p.map f.gap).map l.gapLetter := by
    induction p with
    | nil => rfl
    | cons j p ih =>
      rw [List.map_cons, ← List.singleton_append, mapWord_append, mapWord_gap, toBar_gap, ih]
      rfl
  apply barContext_arrow_ext
  · intro i
    rw [word_comp, toBar_gap, mapWord_gap, barContext_barMap_gap, word_comp, barContext_barMap_gap,
        lis, h.fits]

  · intro t
    rw [word_comp, toBar_top, mapWord_top, barContext_barMap_top, word_comp, barContext_barMap_top]
    cases t
    · simp only [Bool.false_eq_true,↓reduceIte]
      conv_rhs => rw [← List.singleton_append, mapWord_append, mapWord_top, toBar_top, lis]
      rw [h.first];rfl
    · simp only [↓reduceIte]
      rw [mapWord_append, lis, mapWord_top, toBar_top, h.last]

end GapEmbedding
end VertexString

end

end OAI.CategoryTheory.DG

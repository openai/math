import OAI.CategoryTheory.DG.BarGluing.ActionBaseChange

/-!
Base change for prepend squares reduces to the two ends of a string and implies base change for
spans at the vertices.
-/

/-! ## Shrinking a prepend square -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

open MonoidalCategory

namespace BarGluing

section

variable {J : Type u} [Category.{v} J] [HasProjections J]

private abbrev ActiveArrow (x y : J) := ActiveCat.mk x ⟶ ActiveCat.mk y

private theorem pullCuts {x y a b c : J}
    {p : x ⟶ a} {q : y ⟶ b} {r : y ⟶ c}
    {f : ActiveArrow x y} {g : ActiveArrow a b}
    (hp : Projects p) (hc : Cuts q r)
    (e : f.underlying ≫ q = p ≫ g.underlying)
    (h : Projects (f.underlying ≫ r)) :
    Cuts p (f.underlying ≫ r) := by
  refine ⟨hp,h,?_⟩
  rw [f.active.comp_live_compl hc.compl,e,g.active.live_comp]

private theorem split_act (F : SplitDiagram J DG.DGCat)
    {x y a b c d : J} {f : ActiveArrow x y} {g : ActiveArrow a c} {h : ActiveArrow b d}
    {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ c} {q' : y ⟶ d}
    {s : Cuts p q} {t : Cuts p' q'}
    (e : f.underlying ≫ p' = p ≫ g.underlying) (k : f.underlying ≫ q' = q ≫ h.underlying) :
    F.act f ≫ F.split t = F.split s ≫ (F.act g ⊗ₘ F.act h) :=
  F.natural _ _ _ _ _ e k

/-- Shrink to a square of projections. -/
theorem baseChange_of_projection {F : SplitDiagram J DG.DGCat} (h : F.Segal)
    {a x y z : J} {s : ActiveArrow a x} {t : ActiveArrow a y} {u : ActiveArrow x z} {v : ActiveArrow y z}
    (w : CommSq s t u v)
    {a' x' y' z' : J} {s' : ActiveArrow a' x'} {t' : ActiveArrow a' y'} {u' : ActiveArrow x' z'} {v' : ActiveArrow y' z'}
    {aa : a ⟶ a'} {xx : x ⟶ x'} {yy : y ⟶ y'} {zz : z ⟶ z'}
    (pa : Projects aa) (px : Projects xx) (py : Projects yy) (pz : Projects zz)
    (hs : s.underlying ≫ xx = aa ≫ s'.underlying)
    (ht : t.underlying ≫ yy = aa ≫ t'.underlying)
    (hu : u.underlying ≫ zz = xx ≫ u'.underlying)
    (hv : v.underlying ≫ zz = yy ≫ v'.underlying)
    (tame : ∀ {i} {i' : y ⟶ i}, Cuts yy i' → Projects (t.underlying ≫ i'))
    (tame' : ∀ {j} {j' : z ⟶ j}, Cuts zz j' → Projects (u.underlying ≫ j'))
    (b : TwoSidedBeckChevalley (F.act s') (F.act t') (F.act u') (F.act v')) :
    TwoSidedBeckChevalley (F.act s) (F.act t) (F.act u) (F.act v) := by
  obtain ⟨j,q,pq,lq⟩ := HasProjections.proj_exists z (live zz)ᶜ
  have cz : Cuts zz q := ⟨pz,pq,lq⟩
  obtain ⟨i,p,k,pp,hk,pk⟩ := HasProjections.factor (v.underlying ≫ q)
  have cy : Cuts yy p := by
    refine ⟨py,pp,?_⟩
    rw [← hk.live_comp p,pk,v.active.comp_live_compl lq,hv,v'.active.live_comp]
  have ca : Cuts aa (t.underlying ≫ p) := pullCuts pa cy ht (tame cy)
  have cx : Cuts xx (u.underlying ≫ q) := pullCuts px cz hu (tame' cz)
  let r : ActiveArrow i j := ⟨k,hk⟩
  have bi : TwoSidedBeckChevalley (F.act r) (F.act (𝟙 _)) (F.act (𝟙 _)) (F.act r) := by
    rw [SplitDiagram.act_id,SplitDiagram.act_id]
    exact TwoSidedBeckChevalley.id_vert _
  refine TwoSidedBeckChevalley.compare (w.map F.activeCat) (b.tensor bi)
    (h ca) (h cx) (h cy) (h cz)
    (split_act F hs ?_) (split_act F ht ?_) (split_act F hu ?_) (split_act F hv pk.symm)
  · rw [← assoc, ← ActiveCat.underlying_comp, w.w, ActiveCat.underlying_comp, assoc, ← pk, ← assoc]
  · rw [ActiveCat.underlying_id,comp_id]
  · rw [ActiveCat.underlying_id,comp_id]

end

section
variable {C : Type u} [WordGrammar C] {w x y : TermContext C}
open WordTerm

theorem terms_select (r : y.Pos → x.Pos) (hr : Function.Injective r)
    (hc : ∀ i, x.color (r i) = y.color i) (i : y.Pos) :
    terms (x.select y r hr hc) i = (var x (r i)).castColor (hc i) := by
  change ofExpr (x.asVar (r i) _ (hc i)) = _
  generalize_proofs e
  generalize y.color i = c at *
  cases e
  rfl

theorem mapTerms_select (r : y.Pos → x.Pos) (hr : Function.Injective r)
    (hc : ∀ i, x.color (r i) = y.color i) (m : Tuple w x) (i : y.Pos) :
    mapTerms (x.select y r hr hc) m i = (m (r i)).castColor (hc i) := by
  rw [mapTerms, BarGluing.terms_select]
  generalize_proofs e
  generalize y.color i = c at *
  cases e
  exact var_sub m (r i)
end

open Seam Seam.Color VertexString

namespace PrependSquare

variable {s : Seam.{u}} {l m : VertexString s.Node} {x y : TermContext s.Color}

abbrev View (l : VertexString s.Node) (x : TermContext s.Color) :=
  ∀ {w}, BarTerms w l → WordTerm.Tuple w x

def IsProjection (V : View l x) : Prop :=
  ∃ p : l.barContext ⟶ x, Projects p ∧ l.top ∈ live p ∧
    ∀ {w} (P : BarTerms w l), mapTerms p P.toTuple = V P

private theorem selected {V : View l x} (r : x.Pos → l.Pos) (hr : StrictMono r)
    (hc : ∀ i, l.barContext.color (r i) = x.color i)
    (ht : l.top ∈ Set.range r)
    (hv : ∀ {w} (P : BarTerms w l) (i), (P.toTuple (r i)).castColor (hc i) = V P i) :
    IsProjection V :=
  ⟨_,TermContext.projects_select r hr hc,by rw [TermContext.select_live]; exact ht,
    fun P => funext fun _ => (mapTerms_select ..).trans (hv P _)⟩

abbrev bimoduleColor (l : VertexString s.Node) := bimodule (l.color l.top) (l.color 0)
abbrev edgeColor (l : VertexString s.Node) (i : l.Gap) := arrow (l.color i.castSucc) (l.color i.succ)

private theorem toTuple_bimoduleColor {w} (P : BarTerms w l) :
    (P.toTuple l.top).castColor (l.barContext_top) = P.last := by
  rw [BarTerms.toTuple_top, WordTerm.castColor_trans, WordTerm.castColor_refl]

private theorem toTuple_edgeColor {w} (P : BarTerms w l) (i : l.Gap) :
    (P.toTuple i.castSucc).castColor (l.barContext_gap i) = P.edgeTerm i := by
  rw [BarTerms.toTuple_gap, WordTerm.castColor_trans, WordTerm.castColor_refl]

theorem last (l : VertexString s.Node) :
    IsProjection (l := l) (x := ctx⟦bimoduleColor l⟧) (fun P => vt⟦P.last⟧) := by
  refine selected (fun _ => l.top) ?_
    (Fin.cases l.barContext_top (fun i => Fin.elim0 i)) ⟨(0 : Fin 1),rfl⟩ ?_
  · exact fun {i j} e => (e.ne (Subsingleton.elim (α := Fin 1) _ _)).elim
  · exact fun P => Fin.cases (toTuple_bimoduleColor P) (fun i => Fin.elim0 i)

theorem one (l : VertexString s.Node) (i : l.Gap) :
    IsProjection (l := l) (x := ctx⟦edgeColor l i, bimoduleColor l⟧) (fun P => vt⟦P.edgeTerm i,P.last⟧) := by
  refine selected (Fin.cases i.castSucc (fun _ => l.top)) ?_
    (Fin.cases (l.barContext_gap i) (Fin.cases l.barContext_top (fun i => Fin.elim0 i)))
    ⟨(1 : Fin 2),rfl⟩ ?_
  · exact Fin.strictMono_iff_lt_succ.mpr
      (Fin.cases i.castSucc_lt_last (fun k => Fin.elim0 k))
  · exact fun P => Fin.cases (toTuple_edgeColor P i) (Fin.cases (toTuple_bimoduleColor P) (fun k => Fin.elim0 k))

theorem two (l : VertexString s.Node) (i j : l.Gap) (e : i < j) :
    IsProjection (l := l) (x := ctx⟦edgeColor l i, edgeColor l j, bimoduleColor l⟧)
      (fun P => vt⟦P.edgeTerm i,P.edgeTerm j,P.last⟧) := by
  refine selected (Fin.cases i.castSucc (Fin.cases j.castSucc (fun _ => l.top))) ?_
    (Fin.cases (l.barContext_gap i) (Fin.cases (l.barContext_gap j)
      (Fin.cases l.barContext_top (fun i => Fin.elim0 i))))
    ⟨(2 : Fin 3),rfl⟩ ?_
  · exact Fin.strictMono_iff_lt_succ.mpr
      (Fin.cases e (Fin.cases j.castSucc_lt_last (fun k => Fin.elim0 k)))
  · exact fun P => Fin.cases (toTuple_edgeColor P i) (Fin.cases (toTuple_edgeColor P j)
      (Fin.cases (toTuple_bimoduleColor P) (fun k => Fin.elim0 k)))

def Intertwines (f : l ⟶ m) (A : View l x) (B : View m y) (g : ActiveMap x y) : Prop :=
  ∀ {w} (P : BarTerms w l), subst g (A P) = B (P.along f)

private theorem projects_intertwines {f : l ⟶ m} {A : View l x} {B : View m y}
    {g : ActiveMap x y} (c : Intertwines f A B g) {p : l.barContext ⟶ x} {q : m.barContext ⟶ y}
    (ha : ∀ {w} (P : BarTerms w l), mapTerms p P.toTuple = A P)
    (hb : ∀ {w} (P : BarTerms w m), mapTerms q P.toTuple = B P) :
    (barMap f).underlying ≫ q = p ≫ g.underlying := by
  suffices mapTerms ((barMap f).underlying ≫ q) l.universalTerms.toTuple = mapTerms (p ≫ g.underlying) l.universalTerms.toTuple by
    rw [toTuple_universalTerms,mapTerms_var,mapTerms_var] at this
    exact WordTerm.arrow_ext (congrFun this)
  rw [mapTerms_comp,mapTerms_comp,ha,toTuple_universalTerms,mapTerms_var,terms_barMap,hb]
  exact (c _).symm

abbrev shift (p : s.Node) (l : VertexString s.Node) : l.cons p ⟶ l :=
  (drop p).app l

private theorem drop_terms (p : s.Node) (i : l.Pos) (e : i ≠ l.top) :
    ∃ h : (l.cons p).barContext.color i.succ = l.barContext.color i,
      WordTerm.terms (barMap (shift p l)).underlying i =
        (WordTerm.var _ i.succ).castColor h := by
  induction i using Fin.lastCases with
  | last => exact (e rfl).elim
  | cast i =>
    refine ⟨((l.cons p).barContext_gap i.succ).trans (l.barContext_gap i).symm, ?_⟩
    rw [terms_barMap,BarTerms.toTuple_gap]
    change ((l.cons p).universalTerms.edgeTerm i.succ).castColor _ = _
    rw [edgeTerm_universalTerms,WordTerm.asVar_eq,WordTerm.castColor_trans]
    rfl

private theorem projects_drop_complement (p : s.Node) {q : l.barContext ⟶ x} (t : l.top ∈ live q)
    {z} {k : l.barContext ⟶ z} (c : Cuts q k) :
    Projects ((barMap (shift p l)).underlying ≫ k) := by
  rcases c.snd with ⟨r,m⟩
  have e := c.compl
  rw [TermContext.pick_live] at e
  have avoids (i) : r i ≠ l.top := by
    intro h
    have j : l.top ∈ Set.range r := ⟨i,h⟩
    rw [e] at j
    exact j t
  choose h g using fun i => drop_terms p (r i) (avoids i)
  have m' : StrictMono (fun i => (r i).succ) := fun _ _ d =>
    Fin.succ_lt_succ_iff.mpr (m d)
  convert! TermContext.projects_select (y := l.barContext.pre r) _ m' h using 1
  apply WordTerm.arrow_ext
  intro i
  rw [terms_select,WordTerm.terms_comp]
  exact (WordTerm.pullback_var _ _).trans (g i)

def IsBaseChange (F : SplitDiagram (TermContext s.Color) DG.DGCat) (p : s.Node) (f : l ⟶ m) : Prop :=
  TwoSidedBeckChevalley (F.barDiagram.map (VertexString.consMap p f)) (F.barDiagram.map (shift p l))
    (F.barDiagram.map (shift p m)) (F.barDiagram.map f)

theorem by_views {F : SplitDiagram (TermContext s.Color) DG.DGCat} (h : F.Segal)
    {p : s.Node} {f : l ⟶ m} {a z : TermContext s.Color}
    {A : View (l.cons p) a} {X : View (m.cons p) x}
    {Y : View l y} {Z : View m z}
    (aa : IsProjection A) (xx : IsProjection X) (yy : IsProjection Y) (zz : IsProjection Z)
    {i : ActiveMap a x} {j : ActiveMap a y} {k : ActiveMap x z} {n : ActiveMap y z}
    (hs : Intertwines (VertexString.consMap p f) A X i)
    (ht : Intertwines (shift p l) A Y j)
    (hu : Intertwines (shift p m) X Z k)
    (hv : Intertwines f Y Z n)
    (b : TwoSidedBeckChevalley (F.act i) (F.act j) (F.act k) (F.act n)) :
    IsBaseChange F p f := by
  obtain ⟨_,pa,_,ha⟩ := aa
  obtain ⟨_,px,_,hx⟩ := xx
  obtain ⟨_,py,t,hy⟩ := yy
  obtain ⟨_,pz,u,hz⟩ := zz
  have w : CommSq (VertexString.consMap p f) (shift p l) (shift p m) f := ⟨(drop p).naturality f⟩
  exact baseChange_of_projection h (w.map (VertexString.cyclicBar s)) pa px py pz
    (projects_intertwines hs ha hx) (projects_intertwines ht ha hy)
    (projects_intertwines hu hx hz) (projects_intertwines hv hy hz)
    (projects_drop_complement p t) (projects_drop_complement p u) b

end PrependSquare
end BarGluing

end

end OAI.CategoryTheory.DG

/-! Three cases (drop head, drop last, inside) by shrinking to respectively right/right,
left/right, and a trivial square. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

open Seam Seam.Color VertexString

namespace BarGluing.PrependSquare

variable {s : Seam.{u}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
    (h : F.Segal) (rig : F.Rigid) (p : s.Node)

local instance (l : VertexString s.Node) (p : s.Node) :
    NeZero (l.cons p).n := ⟨Nat.succ_ne_zero _⟩

local instance {k : ℕ} (v : Fin (k+2) → s.Node) :
    NeZero (mk (k+1) v).n := ⟨Nat.succ_ne_zero _⟩

private theorem front {l : VertexString s.Node} {w} (P : BarTerms w (l.cons p)) :
    P.last.right (P.edgeTerm 0) = (P.along (shift p l)).last :=
  P.right (l.cons p).top 0 (Fin.succ 0) (Fin.zero_le _)

include h rig in
theorem isBaseChange_head {k} (v : Fin (k+2) → s.Node) :
    IsBaseChange F p (dropHead v) := by
  refine by_views h
    (two _ 0 (Fin.succ 0) (Fin.succ_pos _))
    (PrependSquare.one _ 0)
    (PrependSquare.one _ 0)
    (last _)
    ?_ ?_ ?_ ?_
    (ActionBaseChange.right_right h rig p (v 0) (v (Fin.succ 0)) (v (Fin.last _))).swap
  · intro w P
    have hs := P.stack 0 (Fin.succ 0) (Fin.succ (Fin.succ 0))
      (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
    erw [subst_merge,hs]
    rfl
  · intro w P
    erw [subst_RR,front]
    rfl
  · intro w P
    erw [subst_right,front]
  · intro w P
    have hs := P.right (Fin.last _) 0 (Fin.succ 0) (Fin.zero_le _)
    erw [subst_right,hs]
    rfl

include h rig in
theorem isBaseChange_tail {k} (v : Fin (k+2) → s.Node) :
    IsBaseChange F p (dropLast v) := by
  have b := TwoSidedBeckChevalley.pre
    (weakEq_iso F (swapFirstTwo (arrow p (v 0)) (arrow (v (Fin.last k).castSucc) (v (Fin.last _)))
      (bimodule (v (Fin.last _)) p)))
    (ActionBaseChange.left_right h rig _ _ p (v 0))
  rw [← SplitDiagram.act_comp, ← SplitDiagram.act_comp] at b
  refine by_views h
    (two _ 0 (Fin.last k).succ (Fin.succ_pos _))
    (PrependSquare.one _ 0)
    (PrependSquare.one _ (Fin.last k))
    (last _)
    ?_ ?_ ?_ ?_ b
  · intro w P
    have hs := P.left (Fin.last k).succ.castSucc (Fin.last _) 0 (Fin.le_last _)
    erw [subst_comp,subst_swapFirstTwo,subst_LR,hs]
    rfl
  · intro w P
    erw [subst_comp,subst_swapFirstTwo,subst_RL,front]
    rfl
  · intro w P
    erw [subst_right,front]
  · intro w P
    have hs := P.left (Fin.last k).castSucc (Fin.last _) 0 (Fin.le_last _)
    erw [subst_left,hs]
    rfl

private theorem first' {l : VertexString s.Node} {i j : l.Pos} (e : i = 0) (d : j = l.top) :
    IsProjection (l := l.cons p) (x := ctx⟦arrow p (l.color i), bimodule (l.color j) p⟧)
      (fun P => vt⟦P.run 0 i.succ (Fin.zero_le _),P.back j.succ 0⟧) := by
  cases e; cases d
  exact PrependSquare.one _ 0

private theorem last' {l : VertexString s.Node} {i j : l.Pos} (e : i = 0) (d : j = l.top) :
    IsProjection (l := l) (x := ctx⟦bimodule (l.color j) (l.color i)⟧)
      (fun P => vt⟦P.back j i⟧) := by
  cases e; cases d
  exact last _

include h in
theorem isBaseChange_inside (l : VertexString s.Node) {k} (r : Fin (k+1) → l.Pos) (hr : Monotone r)
    (e : r 0 = 0) (d : r (Fin.last k) = l.top) :
    IsBaseChange F p (l.select r hr) := by
  let g := right (l.color (r (Fin.last k))) p (l.color (r 0))
  refine by_views h
    (first' p e d) (PrependSquare.one _ 0)
    (last' e d) (last _)
    (i := 𝟙 _) (j := g) (k := g) (n := 𝟙 _)
    ?_ ?_ ?_ ?_ ?_
  · intro w P
    rw [subst_id]
    rfl
  · intro w P
    unfold g
    erw [subst_right, P.right]
    rfl
  · intro w P
    unfold g
    erw [subst_right,front]
  · intro w P
    rw [subst_id]
    rfl
  · rw [SplitDiagram.act_id,SplitDiagram.act_id]
    exact TwoSidedBeckChevalley.id_horiz _

include h rig

theorem isBaseChange {l m : VertexString s.Node} (f : l ⟶ m) :
    IsBaseChange F p f := by
  induction f using VertexString.generate with
  | inside _ _ _ e d => exact isBaseChange_inside h p _ _ _ e d
  | head v => exact isBaseChange_head h rig p v
  | tail v => exact isBaseChange_tail h rig p v
  | comp f g u v =>
    unfold IsBaseChange
    rw [show VertexString.consMap p (f ≫ g) = VertexString.consMap p f ≫ VertexString.consMap p g from
      (prepend p).map_comp _ _,Functor.map_comp,Functor.map_comp]
    exact TwoSidedBeckChevalley.horiz u v

end BarGluing.PrependSquare

end

end OAI.CategoryTheory.DG

/-! End of the `HasBarGluing` proofs. From `BeckChevalley` of the prepend squares, colimit
`BeckChevalley` yields `BeckChevalley` for the span. Restricting to `SplitSeam` and pasting
on two sides leads to the reduced separating square. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing

section

open VertexString

variable {V : Type} {β : VertexString V ⥤ DG.DGCat}
    {z : DG.DGCat} {t : β ⟶ (const _).obj z}
    (p q : V)

private theorem comm (l : VertexString V) :
    CommSq ((firstCocone p β).app l) ((whiskerRight (drop p) β).app l)
      (t.app (one p)) (t.app l) :=
  ⟨(t.naturality ((first p).app l)).trans (t.naturality ((drop p).app l)).symm⟩

private theorem last_vertex_eq_drop (p q : V) :
    (tune⟦p,q⟧).vertex (Fin.last 1) = (drop p).app (one q) :=
  VertexString.hom_ext (Fin.cases rfl (fun i => Fin.elim0 i))

theorem Prepend.span [BaseChangeAxioms] (h : Prepend β) (c : IsHocolim (ho t)) :
    BeckChevalley (β.map ((tune⟦p,q⟧).vertex 0))
      (β.map ((tune⟦p,q⟧).vertex (Fin.last 1)))
      (t.app (VertexString.one p)) (t.app (VertexString.one q)) := by
  have d := BaseChangeAxioms.colim (D := prepend p ⋙ β) (E := β)
    (whiskerRight (drop p) β) (fun _ _ f => h p f)
    (isCocone_first p β) c (t.app (one p)) (comm p) (one q)
  rw [last_vertex_eq_drop]; exact d

end

namespace SpanBaseChange

open Seam
variable {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
    (h : F.Segal) (rig : F.Rigid)

include h rig

theorem prepend : Prepend F.barDiagram :=
  fun p _ _ f => (PrependSquare.isBaseChange h rig p f).fst

theorem span [BaseChangeAxioms]
    {z : DG.DGCat} {t : F.barDiagram ⟶ (const _).obj z} (c : IsHocolim (ho t))
    (p q : s.Node) :
    TwoSidedBeckChevalley (F.act (Seam.left p q p)) (F.act (Seam.right q p q))
      (SplitDiagram.leg t p) (SplitDiagram.leg t q) := by
  rw [← VertexString.barMap_left, ← VertexString.barMap_right]
  refine ⟨(prepend h rig).span p q c,?_⟩
  rw [last_vertex_eq_drop]
  exact BaseChangeAxioms.colim_flip (D := VertexString.prepend p ⋙ F.barDiagram) (E := F.barDiagram)
    (whiskerRight (VertexString.drop p) F.barDiagram) (fun _ _ f => (PrependSquare.isBaseChange h rig p f).snd)
    (VertexString.isCocone_first p F.barDiagram) c (t.app _)
    (fun l => (comm p l).flip) (VertexString.one q)

end SpanBaseChange

open MonoidalCategory

def InsertsNullary {C : Type u} [SubstitutionSystem.{v} C] {k x a : TermContext C}
    (c : ContextPartition x k a) (p : NullaryOp k) (s : ActiveMap a x) : Prop :=
  (s.underlying ≫ c.fst = (ContextPartition.leftEmpty a).fst ≫ p.underlying) ∧
  (s.underlying ≫ c.snd = 𝟙 _)

namespace InsertsNullary

variable {C : Type u} [SubstitutionSystem.{v} C] {k a x y z : TermContext C}
    {p : NullaryOp k}
    {s : ActiveMap a x} {t : ActiveMap a y} {u : ActiveMap x z} {v : ActiveMap y z}
    {c : ContextPartition x k a} {d : ContextPartition z k y}
    {F : SplitDiagram (TermContext C) DG.DGCat}

theorem insertsNullary (F : SplitDiagram (TermContext C) DG.DGCat) (h : InsertsNullary c p s) :
    F.act s ≫ F.splitPartition c = DGCat.leftPt (F.nullaryValue p) (F.obj a) := by
  let e : IsEmpty (Slot (ctx⟦⟧ : TermContext C)) := ⟨fun i => Fin.elim0 i⟩
  have g : (F.unit e).inv ≫ F.act p = DGCat.point (F.nullaryValue p) :=
    DGCat.unit_ext rfl
  have r : F.act s ≫ F.splitPartition c =
      F.splitPartition (ContextPartition.leftEmpty a) ≫ (F.act p ⊗ₘ F.act (𝟙 _)) :=
    F.natural _ _ _ _ _ h.1 (by rw [h.2,ActiveCat.underlying_id,comp_id]; rfl)
  have b : F.splitPartition (ContextPartition.leftEmpty a) ≫ ((F.unit e).hom ⊗ₘ 𝟙 _) = (λ_ _).inv := by
    rw [tensorHom_id]
    exact F.cons _ rfl _
  rw [r, SplitDiagram.act_id, DGCat.leftPt, ← g, ← b, assoc, tensorHom_comp_tensorHom,
    Iso.hom_inv_id_assoc,id_comp]

theorem independent
    (seg : F.Segal) (w : CommSq s t u v)
    (h : InsertsNullary c p s) (g : InsertsNullary d p v)
    (l : u.underlying ≫ d.fst = c.fst)
    (r : u.underlying ≫ d.snd = c.snd ≫ t.underlying) :
    TwoSidedBeckChevalley (F.act s) (F.act t) (F.act u) (F.act v) := by
  refine TwoSidedBeckChevalley.compare (w.map F.activeCat)
    (TwoSidedBeckChevalley.leftPt (F.nullaryValue p) (WeakEq.id _) (F.act t))
    (WeakEq.id _) (weakEq_split seg c) (WeakEq.id _) (weakEq_split seg d)
    ?_ ?_ ?_ ?_
  · erw [h.insertsNullary F, id_comp]
  · erw [id_comp,comp_id]
  · rw [← F.act_id]
    exact F.natural _ _ _ _ _ (l.trans (comp_id _).symm) r
  · erw [g.insertsNullary F,id_comp]; rfl

end InsertsNullary

namespace SpanBaseChange

open SplitSeam SplitSeam.Slot

variable {d : SplitSeam.{u}} {i : d.West} {j : d.East} {p q : d.Node}

/-- Full-span sides after translation. -/
private def fullL (i : d.West) (j : d.East) (p q : d.Node) :
    ActiveMap ctx⟦arrow p q,west i p,east j q⟧ ctx⟦west i p,east j p⟧ :=
  contextHom⟦_, _ | .var _ 1, .actEast (.var _ 0) (.var _ 2)⟧

private def fullR (i : d.West) (j : d.East) (p q : d.Node) :
    ActiveMap ctx⟦arrow p q,west i p,east j q⟧ ctx⟦west i q,east j q⟧ :=
  contextHom⟦_, _ | .actWest (.var _ 1) (.var _ 0), .var _ 2⟧

private def insertEastKey (i : d.West) (p : d.Node) (y : d.EastMark j q) :
    ActiveMap ctx⟦arrow p q,west i p⟧ ctx⟦arrow p q,west i p,east j q⟧ :=
  contextHom⟦_, _ | .var _ 0, .var _ 1, .splitSeamKey _ (.east y)⟧

private def insertWestKey (x : d.WestMark i p) (q : d.Node) :
    ActiveMap ctx⟦arrow p q⟧ ctx⟦arrow p q,west i p⟧ :=
  contextHom⟦_, _ | .var _ 0, .splitSeamKey _ (.west x)⟧

local macro "extOneCut" : tactic => `(tactic|
  (apply SplitSeam.ext_arrow
   exact Fin.cases (by rfl) (fun i => Fin.elim0 i)))

local macro "extTwoCuts" : tactic => `(tactic|
  (apply SplitSeam.ext_arrow
   exact Fin.cases (by rfl) (Fin.cases (by rfl) (fun i => Fin.elim0 i))))

private theorem left (k : d.Pair) (p q : d.Node) :
    k.preservesCuts.activeCat.map (Seam.left p q p) = fullL k.west k.east p q := by
  apply ActiveCat.Hom.ext
  extTwoCuts

private theorem right (k : d.Pair) (p q : d.Node) :
    k.preservesCuts.activeCat.map (Seam.right q p q) = fullR k.west k.east p q := by
  apply ActiveCat.Hom.ext
  extTwoCuts

variable {F : SplitDiagram (TermContext d.Slot) DG.DGCat}

private theorem westAct_eq (x : d.WestMark i p) (q : d.Node) :
    westAct x q = insertWestKey x q ≫ actWest i p q := by
  apply ActiveCat.Hom.ext
  extOneCut

private theorem East
    (seg : F.Segal) (i : d.West) (p : d.Node) (y : d.EastMark j q) :
    TwoSidedBeckChevalley (F.act (insertEastKey i p y)) (F.act (actWest i p q))
      (F.act (fullR i j p q)) (F.act (eastHere i y)) := by
  refine InsertsNullary.independent
    (c := ContextPartition.consRight _ (ContextPartition.second _ _ _))
    (d := ContextPartition.second _ _ _)
    (p := insertKey (.east y)) seg ⟨?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ?_ ?_
  · apply ActiveCat.Hom.ext
    extTwoCuts
  · extOneCut
  · extTwoCuts
  · extOneCut
  · extOneCut
  · extOneCut
  · extOneCut

private theorem West
    (seg : F.Segal) (x : d.WestMark i p) (y : d.EastMark j q) :
    TwoSidedBeckChevalley (F.act (insertWestKey x q)) (F.act (eastAct p y))
      (F.act (insertEastKey i p y ≫ fullL i j p q)) (F.act (westHere x j)) := by
  refine InsertsNullary.independent
    (c := ContextPartition.second _ _ _)
    (d := ContextPartition.first _ _)
    (p := insertKey (.west x)) seg ⟨?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩ ?_ ?_
  · apply ActiveCat.Hom.ext
    extTwoCuts
  all_goals extOneCut

theorem splitSeam [BaseChangeAxioms] {d : SplitSeam.{0}} (k : d.Pair)
    {F : SplitDiagram (TermContext d.Slot) DG.DGCat} (h : F.Segal)
    (r : (k.preservesCuts.pullObj F).Rigid)
    {z : DG.DGCat} {t : (k.preservesCuts.pullObj F).barDiagram ⟶ (const _).obj z}
    (c : IsHocolim (ho t))
    {p q : d.Node} (x : d.WestMark k.west p) (y : d.EastMark k.east q) :
    TwoSidedBeckChevalley (F.act (eastAct p y)) (F.act (westAct x q))
      (F.act (westHere x k.east) ≫ SplitDiagram.leg t p)
      (F.act (eastHere k.west y) ≫ SplitDiagram.leg t q) := by
  have b : TwoSidedBeckChevalley (F.act (fullL k.west k.east p q)) (F.act (fullR k.west k.east p q))
      (SplitDiagram.leg t p) (SplitDiagram.leg t q) := by
    erw [← left k, ← right k]
    have g : (k.preservesCuts.pullObj F).Segal := by
      intro _ _ _ _ _ w
      exact h (k.preservesCuts.cuts w)
    exact span g r c p q
  have l := (West h x y).swap
  rw [SplitDiagram.act_comp] at l
  rw [westAct_eq,SplitDiagram.act_comp]
  exact l.vert ((East h k.west p y).horiz b)

end SpanBaseChange

theorem hasBarGluing_of_baseChange [BaseChangeAxioms] : HasBarGluing where
  span h r _ _ c := SpanBaseChange.span h r c
  prepend := SpanBaseChange.prepend
  of_prepend h _ _ c p q := h.span p q c
  splitSeam := SpanBaseChange.splitSeam
  left_left := ActionBaseChange.left_left
  right_right := ActionBaseChange.right_right
  left_right := ActionBaseChange.left_right
  left_change := ActionBaseChange.left_change
  right_change := ActionBaseChange.right_change
  cancel_horiz w := BeckChevalley.cancel_horiz w
  cancel_vert w := BeckChevalley.cancel_vert w

end BarGluing

end

end OAI.CategoryTheory.DG

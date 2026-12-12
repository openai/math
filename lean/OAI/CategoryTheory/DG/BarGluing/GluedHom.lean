import OAI.CategoryTheory.DG.BarGluing.SpanBaseChange
import OAI.CategoryTheory.DG.BarGluing.TraceComparison
import OAI.CategoryTheory.DG.MoritaDescent

/-!
For a rigid Segal seam, the cohomology of a joined Hom agrees with that of the derived trace of the
bimodule of morphisms between the actions. The isomorphism respects marked terms.
-/

/-! ## `HasTraceFormula` for a rigid seam -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace BarGluing.GluedHom
open Seam Seam.Color MonoidalCategory _root_.OAI.CategoryTheory.DG.DGCat TraceFormula

variable {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DG.DGCat} {p q : s.Node}

local macro "spot" : tactic => `(tactic|
  (apply WordGrammar.hom_ext
   exact Fin.cases (by funext e; cases e <;> rfl)
     (fun i => Fin.elim0 i)))

local macro "spotTwo" : tactic => `(tactic|
  (apply WordGrammar.hom_ext
   exact Fin.cases (by funext e; cases e <;> rfl)
     (Fin.cases (by funext e; cases e <;> rfl)
     (fun i => Fin.elim0 i))))

abbrev spanContext (p q : s.Node) := ctx⟦arrow p q,bimodule q p⟧
abbrev doubledContext (p q : s.Node) := ctx⟦arrow p q,arrow p q,bimodule q p⟧
abbrev arrowContext (p q : s.Node) := ctx⟦arrow p q⟧
abbrev arrowPair (p q : s.Node) := ctx⟦arrow p q,arrow p q⟧
abbrev moduleContext (p q : s.Node) := ctx⟦bimodule q p⟧

variable (F p q)

def splitArrows : ContextPartition (doubledContext p q) (arrowPair p q) (moduleContext p q) :=
  .consLeft _ (.first _ _)

def splitSpan : F.obj (spanContext p q) ⟶ F.obj (arrowContext p q) ⊗ F.obj (moduleContext p q) :=
  F.splitPartition (.first _ _)

def splitFirst : F.obj (doubledContext p q) ⟶ F.obj (arrowContext p q) ⊗ F.obj (spanContext p q) :=
  F.splitPartition (.first _ _)

def splitSecond : F.obj (doubledContext p q) ⟶ F.obj (arrowContext p q) ⊗ F.obj (spanContext p q) :=
  F.splitPartition (.second _ _ _)

lemma splitSecond_swap_eq_splitFirst :
    (splitSecond F p q ≫ (_ ◁ splitSpan F p q)) ≫ TraceFormula.swapFirstTwo _ _ =
    splitFirst F p q ≫ (_ ◁ splitSpan F p q) := by
  let O := F.splitPartition (splitArrows p q)
  let c : ContextPartition (arrowPair p q) (arrowContext p q) (arrowContext p q) := .first _ _
  let P := F.splitPartition c
  have f : O ≫ (P ▷ _) ≫ (α_ _ _ _).hom = splitFirst F p q ≫ (_ ◁ splitSpan F p q) :=
    F.coassoc c.cuts
      (ContextPartition.first (arrow p q) (moduleContext p q)).cuts (splitArrows p q).cuts
      (ContextPartition.first (arrow p q) (spanContext p q)).cuts
      (by spot) (by spot) (by spot)
  have g : O ≫ ((F.split c.cuts.flip) ▷ _) ≫ (α_ _ _ _).hom = splitSecond F p q ≫ (_ ◁ splitSpan F p q) :=
    F.coassoc c.cuts.flip
      (ContextPartition.first (arrow p q) (moduleContext p q)).cuts (splitArrows p q).cuts
      (ContextPartition.second (arrow p q) (arrow p q) (moduleContext p q)).cuts
      (by spot) (by spot) (by spot)
  rw [F.flip c.cuts] at g
  rw [← f, ← g]
  simp [TraceFormula.swapFirstTwo,P]
  rw [← comp_whiskerRight_assoc (β_ _ _).hom]
  simp [SplitDiagram.splitPartition]

variable {F p q} (k : GluedHom F p q)

def sourceSquare :
    SplitSquare (F.obj (arrowContext p q)) (F.obj (doubledContext p q)) (F.obj (spanContext p q))
      (F.obj ctx⟦arrow p q,bimodule p p⟧) (F.obj ctx⟦bimodule p p⟧) where
  fork := splitSecond F p q
  step := F.act (LR p q p q)
  insertPoint := k.insertSource
  split := F.splitPartition (.first _ _)
  entry := F.act (left p q p)
  point := k.x
  seam := by
    rw [← id_tensorHom, ← F.act_id]
    exact F.natural
      (ContextPartition.second (arrow p q) (arrow p q) (moduleContext p q)).cuts
      (ContextPartition.first (arrow p q) ctx⟦bimodule p p⟧).cuts _ _ _
      (by spot) (by spot)
  slot := k.insertSource_split.trans (Grassmann.alongA_eq ..).symm

def targetSquare :
    SplitSquare (F.obj (arrowContext p q)) (F.obj (doubledContext p q)) (F.obj (spanContext p q))
      (F.obj ctx⟦arrow p q,bimodule q q⟧) (F.obj ctx⟦bimodule q q⟧) where
  fork := splitFirst F p q
  step := F.act (RL p q p q)
  insertPoint := k.insertTarget
  split := F.splitPartition (.first _ _)
  entry := F.act (right q p q)
  point := k.y
  seam := by
    rw [← id_tensorHom, ← F.act_id]
    exact F.natural
      (ContextPartition.first (arrow p q) (spanContext p q)).cuts
      (ContextPartition.first (arrow p q) ctx⟦bimodule q q⟧).cuts _ _ _
      (by spot) (by spot)
  slot := k.insertTarget_split.trans (Grassmann.alongA_eq ..).symm

variable {Z : DG.DGCat} {t : F.barDiagram ⟶ (const _).obj Z}

abbrev CompatibleTerms := CompatiblePair k.sourceSquare k.targetSquare

def CompatibleTerms.spanFactorization {k : GluedHom F p q} (u : k.CompatibleTerms) : k.SpanFactorization :=
  ⟨u.span.center,u.span.leftClass,u.span.rightClass⟩

def CompatibleTerms.traceFactorization {k : GluedHom F p q}
    (b : BeckChevalley k.sourceSquare.step k.targetSquare.step (F.act (right p p q)) (F.act (left p q q)))
    (u : k.CompatibleTerms) : k.TraceFactorization where
  a := u.graphTerm.center.2
  up := k.sourceSquare.step.obj u.graphTerm.center.1
  down := k.targetSquare.step.obj u.graphTerm.center.1
  middle := obj_congr b.sq.w _
  f := u.graphTerm.leftClass
  g := u.graphTerm.rightClass

lemma duplicated_compatibleTerms
    (b : BeckChevalley k.sourceSquare.step k.targetSquare.step (F.act (right p p q)) (F.act (left p q q)))
    (u : k.SpanFactorization) (v : k.TraceFactorization) (z : Duplicates u v) :
    ∃ w : k.CompatibleTerms, CompatibleTerms.spanFactorization w = u ∧ CompatibleTerms.traceFactorization b w = v := by
  rcases v with ⟨a,U,V,mid,f,g⟩
  obtain ⟨⟨w,up,dn,h,j⟩,l,r⟩ := z
  dsimp only at up dn
  subst U V
  exact ⟨{ graphTerm := ⟨(w,a),g,f⟩
           span := ⟨u.d,u.g,u.f⟩
           sourceSplit := h, targetSplit := j
           insertPoint_leftClass := l, insertPoint_rightClass := r },
    rfl, rfl⟩

theorem trace_equiv_on_terms
    (h : F.Segal)
    (sun : BeckChevalley k.sourceSquare.step k.targetSquare.step (F.act (right p p q)) (F.act (left p q q)))
    (moon : BeckChevalley k.sourceSquare.entry k.targetSquare.entry (SplitDiagram.leg t p) (SplitDiagram.leg t q)) :
    MarkedEquiv
      ⟨k.joinedHom t,fun i : k.CompatibleTerms => (CompatibleTerms.spanFactorization i).enter t⟩
      ⟨DG.derivedCoend k.coefficients,fun i => (CompatibleTerms.traceFactorization sun i).enter⟩ :=
  trace_equiv_of_baseChange (h:=k.sourceSquare) (j:=k.targetSquare) (fun i : k.CompatibleTerms => i)
    (h (ContextPartition.first (arrow p q) ctx⟦bimodule p p⟧).cuts).1
    (h (ContextPartition.first (arrow p q) ctx⟦bimodule q q⟧).cuts).1
    (splitSpan F p q) (h (ContextPartition.first (arrow p q) (moduleContext p q)).cuts)
    (h (ContextPartition.second (arrow p q) (arrow p q) (moduleContext p q)).cuts)
    (splitSecond_swap_eq_splitFirst F p q) sun moon

section pins
variable (e : NullaryArrow p q)

def insertFirst : ActiveMap ctx⟦arrow p q,bimodule q p⟧ ctx⟦arrow p q,arrow p q,bimodule q p⟧ :=
  contextHom⟦_, _ | e.toTerm _, .var _ 0, .var _ 1⟧

def insertSecond : ActiveMap ctx⟦arrow p q,bimodule q p⟧ ctx⟦arrow p q,arrow p q,bimodule q p⟧ :=
  contextHom⟦_, _ | .var _ 0, e.toTerm _, .var _ 1⟧

lemma insertsNullary_here (n r : s.Node) :
    InsertsNullary (.first _ _) e.toMap (e.here n r) := by
  constructor
  · cases e <;> spot
  · cases e <;> spot

lemma spec_first : InsertsNullary (.first _ _) e.toMap (insertFirst e) := by
  constructor
  · cases e <;> spot
  · cases e <;> spotTwo

lemma spec_second : InsertsNullary (.second _ _ _) e.toMap (insertSecond e) := by
  constructor
  · cases e <;> spot
  · cases e <;> spotTwo

lemma insertFirst_eq_insertSecond :
    e.here q p ≫ insertFirst e = e.here q p ≫ insertSecond e := by
  apply ActiveCat.Hom.ext
  cases e <;>
    apply WordGrammar.hom_ext <;>
    exact Fin.cases (by funext e; cases e; rfl)
      (Fin.cases (by funext e; cases e; rfl)
      (Fin.cases (by funext e; cases e <;> rfl)
      (fun i => Fin.elim0 i)))

lemma insertFirst_RL :
    insertFirst e ≫ RL p q p q = right q p q ≫ e.here q q := by
  apply ActiveCat.Hom.ext; cases e <;> spotTwo

lemma insertSecond_LR :
    insertSecond e ≫ LR p q p q = left p q p ≫ e.here p p := by
  apply ActiveCat.Hom.ext; cases e <;> spotTwo

end pins

section

open GrassmannH
variable {A B C : DG.DGCat}

lemma mapsHomTo_comp (s : A ⟶ B) (t : B ⟶ C) {x y u v z w}
    {f : GrassmannHomH A x y} {g : GrassmannHomH B u v} {h : GrassmannHomH C z w}
    (e : MapsHomTo s f g)
    (p : MapsHomTo (s ≫ t) f h) : MapsHomTo t g h := by
  obtain ⟨rfl,rfl,rfl⟩ := e
  obtain ⟨rfl,rfl,rfl⟩ := p
  exact ⟨rfl,rfl,(via_comp s t f).symm⟩

lemma push_insertsNullary (s : B ⟶ C) (t : C ⟶ A ⊗ B) (a : A.Obj)
    (q : s ≫ t = DGCat.leftPt a B)
    {x y u v} {f : GrassmannHomH B x y} {g : GrassmannHomH C u v}
    (e : MapsHomTo s f g) :
    MapsHomTo t g (tensorIdLeft A a f) := by
  refine mapsHomTo_comp s t e ?_
  rw [q,← Grassmann.alongB_eq]
  refine ⟨rfl,rfl,?_⟩
  apply ((represents_rep f).via (Grassmann.alongB a B)).unique
  rw [Grassmann.via_alongB]
  exact (represents_one (Morita.IndexedCategory.ofCategory A) a).pair (represents_rep f)

end

theorem duplicates_of_fromGenerator (u : k.SpanFactorization) (v : k.TraceFactorization) (pinned : FromGenerator u v) :
    Duplicates u v := by
  rcases v with ⟨a,U,V,h,f,g⟩
  obtain ⟨e,m,d,r,vf,vg⟩ := pinned
  dsimp only at r
  subst a
  let w := (F.act (insertFirst e)).obj u.d
  have ww : w = (F.act (insertSecond e)).obj u.d := by
    have i := congrArg F.act (insertFirst_eq_insertSecond e)
    rw [SplitDiagram.act_comp,SplitDiagram.act_comp] at i
    unfold w
    rw [← d]
    exact obj_congr i m
  refine ⟨⟨w,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [ww]
    have i := congrArg F.act (insertSecond_LR e)
    rw [SplitDiagram.act_comp,SplitDiagram.act_comp] at i
    obtain ⟨_,end_,_⟩ := vf
    exact (obj_congr i u.d).trans end_
  · have i := congrArg F.act (insertFirst_RL e)
    rw [SplitDiagram.act_comp,SplitDiagram.act_comp] at i
    obtain ⟨start,_,_⟩ := vg
    exact (obj_congr i u.d).trans start
  · rw [ww]
    exact obj_congr ((spec_second e).insertsNullary F) u.d
  · exact obj_congr ((spec_first e).insertsNullary F) u.d
  · exact push_insertsNullary _ _ _ ((insertsNullary_here e p p).insertsNullary F) vf
  · exact push_insertsNullary _ _ _ ((insertsNullary_here e q q).insertsNullary F) vg

lemma traceIso_exists [HasBarGluing] (h : F.Segal) (r : F.Rigid)
    (c : IsHocolim (ho t)) : Nonempty (k.TraceIso t) := by
  have sun : BeckChevalley k.sourceSquare.step k.targetSquare.step (F.act (right p p q)) (F.act (left p q q)) :=
    (HasBarGluing.left_right h r p q p q).fst
  have moon : BeckChevalley k.sourceSquare.entry k.targetSquare.entry (SplitDiagram.leg t p) (SplitDiagram.leg t q) :=
    (HasBarGluing.span h r c p q).fst
  obtain ⟨beam,bij,follow⟩ := k.trace_equiv_on_terms h sun moon
  have dup (u : k.SpanFactorization) (v : k.TraceFactorization) (z : Duplicates u v) :
      GrassmannH.map beam (u.enter t) = v.enter := by
    obtain ⟨w,rfl,rfl⟩ := duplicated_compatibleTerms k sun u v z
    exact follow w
  exact ⟨⟨beam,bij,dup,fun u v z => dup u v (duplicates_of_fromGenerator k u v z)⟩⟩

end BarGluing.GluedHom

namespace BarGluing

theorem hasTraceFormula_of_gluing [HasBarGluing] : HasTraceFormula where
  exists_traceIso h r _ _ c _ _ k := k.traceIso_exists h r c

end BarGluing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.BarGluing

instance instHasBarGluing : HasBarGluing := hasBarGluing_of_baseChange

end OAI.CategoryTheory.DG.BarGluing

namespace OAI.CategoryTheory.DG.BarGluing

instance instHasTraceFormula : HasTraceFormula := hasTraceFormula_of_gluing

end OAI.CategoryTheory.DG.BarGluing

import OAI.CategoryTheory.DG.SeamRigidity

/-!
Composition and nullary operations of a word grammar determine the action of its marked generators.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

open Seam

namespace BarGluing

structure CompositionIndex (s : Seam.{u}) (C : Type u') [SubstitutionSystem.{v} C] where
  homColor : s.Node → s.Node → C
  generator {p q} : NullaryArrow p q → (ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk ctx⟦homColor p q⟧)
  composite {p q r} : NullaryArrow p q → NullaryArrow q r → (ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk ctx⟦homColor p r⟧)
  left {p q} : NullaryArrow p q → (r : s.Node) →
    (ActiveCat.mk ctx⟦homColor q r⟧ ⟶ ActiveCat.mk ctx⟦homColor p r⟧)
  right {p q} : NullaryArrow p q → (r : s.Node) →
    (ActiveCat.mk ctx⟦homColor r p⟧ ⟶ ActiveCat.mk ctx⟦homColor r q⟧)
  right_unit {p q} (a : NullaryArrow p q) :
    generator (.unit p) ≫ right a p = generator a
  left_unit {p q} (a : NullaryArrow p q) :
    generator (.unit q) ≫ left a q = generator a
  middle {p q} (a : NullaryArrow p q) (b : NullaryArrow q p) :
    composite a b ≫ right a p = composite b a ≫ left a q

def CompositionIndex.markedComposition {s : Seam.{u}} {C : Type u'} [SubstitutionSystem.{v} C]
    (I : CompositionIndex s C) (F : SplitDiagram (TermContext C) DG.DGCat) :
      MarkedComposition s where
  arrowCat p q := F.obj ctx⟦I.homColor p q⟧
  generator a := F.nullaryValue (I.generator a)
  composite a b := F.nullaryValue (I.composite a b)
  left a r := F.act (I.left a r)
  right a r := F.act (I.right a r)

end BarGluing

namespace WordGrammar

theorem single_output_ext {C : Type u} [WordGrammar C] [∀ c : C, Nonempty (Edge c)]
    {x : TermContext C} {c : C}
    {f g : ActiveCat.mk x ⟶ ActiveCat.mk ctx⟦c⟧}
    (h : ∀ e, (f.underlying.term 0).word e = (g.underlying.term 0).word e) : f = g :=
  ActiveCat.Hom.ext (hom_ext (Fin.cases (funext h) (fun i => Fin.elim0 i)))

end WordGrammar

open WordGrammar

def Seam.colorComposition (s : Seam.{u}) : BarGluing.CompositionIndex s s.Color where
  homColor := Color.arrow
  generator := NullaryArrow.toMap
  composite := NullaryArrow.compose
  left := NullaryArrow.left
  right := NullaryArrow.right
  right_unit a := single_output_ext (by cases a <;> exact fun | () => rfl)
  left_unit a := single_output_ext (by cases a <;> exact fun | () => rfl)
  middle a b := single_output_ext (by cases a <;> cases b <;> exact fun | () => rfl)

namespace WordTerm
variable {s : Seam.{u}} {x : TermContext s.ArrowColor} {p q r : s.Node}

private theorem spans_plain {a : DirectedEdge s.Node} {l : Word x}
    (h : Runs Letter.profile a l) : Spans a l where
  runs := h
  fits _ _ := trivial
  order := List.pairwise_of_forall (fun _ _ => trivial)

private def generatorWord (x : TermContext s.ArrowColor) : NullaryArrow p q → Word x
  | .unit _ => []
  | .mark k => [.key ⟨_,_,k⟩]

def ofGenerator (x : TermContext s.ArrowColor) (a : NullaryArrow p q) : WordTerm x ⟨p, q⟩ where
  vars := 0
  word _ := generatorWord x a
  spans _ := by
    cases a
    · exact spans_plain rfl
    · exact spans_plain ⟨rfl, rfl⟩
  linear w hw := by
    cases a with
    | unit => simp [generatorWord]
    | mark k =>
      change (fun j => w (.key j)) = 0 at hw
      simp [generatorWord, Letter.key, show ∀ j, w (.key j) = 0 from congrFun hw]

def compGenerators (a : WordTerm x ⟨p, q⟩) (b : WordTerm x ⟨q, r⟩) : WordTerm x ⟨p, r⟩ where
  vars := a.vars + b.vars
  word _ := a.word () ++ b.word ()
  spans _ := spans_plain ((a.spans ()).runs.append (b.spans ()).runs)
  linear w hw := by
    rw [Multiset.map_add, Multiset.sum_add, ← a.linear w hw, ← b.linear w hw]
    simp_rw [weight_append]
    rw [Finset.sum_add_distrib]
    rfl

end WordTerm

def Seam.arrowColorComposition (s : Seam.{u}) : BarGluing.CompositionIndex s s.ArrowColor where
  homColor := ArrowColor.mk
  generator a := contextHom⟦_, _ | .ofGenerator _ a⟧
  composite a b := contextHom⟦_, _ | .compGenerators (.ofGenerator _ a) (.ofGenerator _ b)⟧
  left a _ := contextHom⟦_, _ | .compGenerators (.ofGenerator _ a) (.var _ 0)⟧
  right a _ := contextHom⟦_, _ | .compGenerators (.var _ 0) (.ofGenerator _ a)⟧
  right_unit a := single_output_ext (by cases a <;> exact fun | () => rfl)
  left_unit a := single_output_ext (by cases a <;> exact fun | () => rfl)
  middle a b := single_output_ext (by cases a <;> cases b <;> exact fun | () => rfl)

namespace Seam
variable {s : Seam.{u}} {p q r : s.Node}

abbrev arrowColorIn (s : Seam.{u}) := s.arrowColorWordMap.rename.preservesSlots.activeCat

theorem arrowColorIn_nullary (a : NullaryArrow p q) :
    s.arrowColorIn.map (s.arrowColorComposition.generator a) = a.toMap :=
  single_output_ext (by cases a <;> exact fun | () => rfl)

theorem arrowColorIn_compose (a : NullaryArrow p q) (b : NullaryArrow q r) :
    s.arrowColorIn.map (s.arrowColorComposition.composite a b) = a.compose b :=
  single_output_ext (by cases a <;> cases b <;> exact fun | () => rfl)

theorem arrowColorIn_left (a : NullaryArrow p q) (r : s.Node) :
    s.arrowColorIn.map (s.arrowColorComposition.left a r) = a.left r :=
  single_output_ext (by cases a <;> exact fun | () => rfl)

theorem arrowColorIn_right (a : NullaryArrow p q) (r : s.Node) :
    s.arrowColorIn.map (s.arrowColorComposition.right a r) = a.right r :=
  single_output_ext (by cases a <;> exact fun | () => rfl)

end Seam

namespace SplitSeam.Pair
variable {d : SplitSeam.{u}} (k : d.Pair) {x y : TermContext d.toSeam.ArrowColor}

private abbrev direct (d : SplitSeam.{u}) := d.arrowWordMap.rename.raw

private abbrev via := d.toSeam.arrowColorWordMap.rename.raw ⋙ k.functor

private def offset (i : (direct d |>.obj x).Pos) : (via k |>.obj x).Pos :=
  k.bundle.place i ()

private theorem offset_strict : StrictMono (k.offset (x := x)) :=
  fun _ _ h => TermContext.Blocks.lt _ _ _ h _ _

private def face (x : TermContext d.toSeam.ArrowColor) : (via k).obj x ⟶ (direct d).obj x :=
  TermContext.select _ _ k.offset k.offset_strict.injective (fun i =>
    TermContext.color_block (d.toSeam.arrowColorWordMap.rename.raw.obj x) k.block i (k.edge _ ()))

private theorem face_eq (x : TermContext d.toSeam.ArrowColor) :
    ∃ e, k.face x = eqToHom e := by
  have p : Projects (k.face x) := TermContext.projects_select _ k.offset_strict _
  have hs : Function.Surjective (k.offset (x := x)) :=
    k.bundle.by_place fun i _ => ⟨i, rfl⟩
  have h : live (𝟙 _) = live (k.face x) := by
    rw [face, TermContext.select_live, hs.range_eq, live_id]
  obtain ⟨e, w⟩ := HasProjections.proj_unique (Projects.id_mem _) p h
  exact ⟨e, w.symm.trans (id_comp _)⟩

private theorem face_word (i : x.Pos) :
    ((k.face x).term i).word () = [.var (k.offset i) ()] := by
  suffices ∀ c h, ((via k |>.obj x).asVar (k.offset i) c h).word () =
      [.var (k.offset i) ()] from this _ _
  intro c h; subst c; rfl

private theorem face_mapWord (l : Word x) :
    k.bundle.mapWord (l.map d.toSeam.arrowColorWordMap.letter) =
      expand (Expr.write (k.face x).term) (l.map d.arrowWordMap.letter) := by
  simp only [Bundle.mapWord, expand, List.flatMap_map]
  congr 1
  funext i
  rcases i with ⟨(⟨j,_⟩|_),_⟩
  · simp only [expandOne, WordMap.letter_sym, WordMap.symbol, Bundle.mapSymbol, Expr.write]
    erw [k.face_word]
    rfl
  · rfl

private theorem face_nat (f : x ⟶ y) :
    (via k).map f ≫ k.face y = k.face x ≫ (direct d).map f := by
  apply SplitSeam.ext_arrow
  intro i
  change expand _ (((k.face y).term i).word ()) = _
  rw [k.face_word i, Letter.var, expand_atom]
  exact (k.bundle.arrow_place (d.toSeam.arrowColorWordMap.rename.raw.map f) i ()).trans
    (k.face_mapWord ((f.term i).word ()))

theorem factor_arrow :
    d.toSeam.arrowColorWordMap.rename.functor ⋙ k.functor = d.arrowWordMap.rename.functor := by
  simp only [SubstitutionMap.functor, TermContext.normalization_eq_id, Functor.comp_id]
  change via k = direct d
  choose e h using k.face_eq
  refine CategoryTheory.Functor.ext e ?_
  intro x y f
  have w := k.face_nat f
  rw [h, h] at w
  rw [← Category.assoc, ← w]
  simp

end SplitSeam.Pair

namespace SplitDiagram

variable {s : Seam.{u}}

def actionOfGenerators (F : SplitDiagram (TermContext s.ArrowColor) DG.DGCat) :
    BarGluing.MarkedComposition s :=
  s.arrowColorComposition.markedComposition F

theorem actionOfGenerators_band (F : SplitDiagram (TermContext s.Color) DG.DGCat) :
    (s.arrowColorWordMap.rename.preservesSlots.pullObj F).actionOfGenerators = F.seamAction := by
  unfold actionOfGenerators BarGluing.CompositionIndex.markedComposition seamAction
  congr 1
  · funext p q a
    exact congrArg F.nullaryValue (arrowColorIn_nullary a)
  · funext p q r a b
    exact congrArg F.nullaryValue (arrowColorIn_compose a b)
  · funext p q a r
    exact congrArg F.act (arrowColorIn_left a r)
  · funext p q a r
    exact congrArg F.act (arrowColorIn_right a r)

theorem actionOfGenerators_splitSeam {d : SplitSeam.{u}} (k : d.Pair)
    (F : SplitDiagram (TermContext d.Slot) DG.DGCat) :
    (d.arrowWordMap.rename.preservesSlots.pullObj F).actionOfGenerators =
    (k.preservesCuts.pullObj F).seamAction := by
  rw [← actionOfGenerators_band]
  let m := d.toSeam.arrowColorWordMap.rename.preservesSlots.toPreservesCuts
  let n := d.arrowWordMap.rename.preservesSlots.toPreservesCuts
  suffices n.pullObj F = (m.comp k.preservesCuts).pullObj F from congrArg actionOfGenerators this
  have aux {u v : TermContext d.toSeam.ArrowColor ⥤ TermContext d.Slot}
        (h : PreservesCuts u) (g : PreservesCuts v) (e : u = v) :
        h.pullObj F = g.pullObj F := by subst v; rfl
  exact aux _ _ k.factor_arrow.symm

end SplitDiagram

end

end OAI.CategoryTheory.DG

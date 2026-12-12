import OAI.CategoryTheory.DG.DiagramDecomposition
import OAI.CategoryTheory.DG.ModuleStrings

/-!
Changes of colors and path reversal induce comparison maps on algebra and module indexing diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace SplitSeam

variable {d e : SplitSeam.{0}}
open ModuleStrings

structure PreservesStrings {s : d.Slot → e.Slot} (R : SubstitutionMap s)
    (j : d.Node → e.Node) (b c : Bool) : Prop where
  arrowColors (x : VertexString d.Node) (i : x.Gap) :
    s (((d.algebraIndex b).obj x).color (orientGap b i)) =
      ((e.algebraIndex c).obj (x.relabel j)).color (orientGap c i)
  words {x y} {f : x ⟶ y} {i l} (h : HasInputs (d := d) f i l) :
    HasInputs (R.raw.map f) i (flipList c (flipList b l))

private theorem flipList_map_flipList {α β : Type} (b c : Bool) (r : α → β) (l : List α) :
    flipList c (flipList b ((flipList b l).map r)) =
      (flipList c l).map r := by
  cases b <;> cases c <;> simp [flipList, List.map_reverse]

theorem HasInputs.format {x y : TermContext e.Slot} {f : x ⟶ y} {i l} (h : HasInputs f i l) :
    HasInputs (TermContext.normalization.map f) i l := by
  have u : HasInputs (f ≫ y.toNormalized) i (l.map _root_.id) := by
    rw [List.map_id]
    exact (HasInputs.select ..).final h
  have v := u.initial (u := _root_.id) (f := x.fromNormalized) (fun _ => HasInputs.select ..)
  rwa [List.map_id] at v

section
variable {x y : TermContext d.Slot} {f : x ⟶ y} {α : Type}

def reindexSelect (p : α ≃ x.Pos) (q : α ≃ y.Pos)
    (h : ∀ i, x.color (p i) = y.color (q i)) :
    x ⟶ y :=
  x.select y _ (q.symm.trans p).injective
    fun i => (h _).trans (congrArg y.color (q.apply_symm_apply i))

theorem reindex_hasInputs (p : α ≃ x.Pos) (q : α ≃ y.Pos)
    (h) (i) : HasInputs (reindexSelect p q h) (q i) [p i] := by
  have e : HasInputs (reindexSelect p q h) (q i) [p (q.symm (q i))] :=
    HasInputs.select ..
  rwa [q.symm_apply_apply] at e

theorem reindex_active (p : α ≃ x.Pos) (q : α ≃ y.Pos) (h) :
    Active (reindexSelect p q h) := by
  intro k
  obtain ⟨i, rfl⟩ := p.surjective k
  exact ⟨_, ((reindex_hasInputs p q h i).wire _).mpr (List.mem_singleton.mpr rfl)⟩

private theorem reindex_inv (p : α ≃ x.Pos) (q : α ≃ y.Pos) (h h') :
    reindexSelect p q h ≫ reindexSelect q p h' = 𝟙 _ := by
  apply HasInputs.same
  intro k
  obtain ⟨i, rfl⟩ := p.surjective k
  exact ⟨_, (reindex_hasInputs q p h' i).final (reindex_hasInputs p q h i), HasInputs.id ..⟩

theorem reindex_iso (p : α ≃ x.Pos) (q : α ≃ y.Pos) (h) :
    IsIso (reindexSelect p q h) :=
  ⟨reindexSelect q p (fun _ => (h _).symm), reindex_inv .., reindex_inv ..⟩

theorem isEqToHom_hasInputs {r : y.Pos → x.Pos} (hr : StrictMono r)
    (h : ∀ j, HasInputs f j [r j]) (ha : Active f) :
    IsEqToHom f :=
  IsEqToHom.of_projects (proj_of_hasInputs r hr h) ha

end

variable {x y l r : VertexString d.Node}

namespace PreservesStrings

variable {s : d.Slot → e.Slot} {R : SubstitutionMap s} {j : d.Node → e.Node} {b c : Bool}
    (m : PreservesStrings R j b c)

include m

private theorem preservesInputs {α : Type} {x y} {f : x ⟶ y} {i} {l : List α} {r}
    (h : HasInputs (d := d) f i ((flipList b l).map r)) :
    HasInputs (R.functor.map f) i ((flipList c l).map r) := by
  have v := m.words h
  rw [flipList_map_flipList] at v
  exact v.format

private theorem preservesInputsOne {x y} {f : x ⟶ y} {i k}
    (h : HasInputs (d := d) f i [k]) :
    HasInputs (R.functor.map f) i [k] := by
  have v := m.words h
  rw [flipList_one, flipList_one] at v
  exact v.format

def algebraApp (x : VertexString d.Node) :
    R.functor.obj ((d.algebraIndex b).obj x) ⟶ (e.algebraIndex c).obj (x.relabel j) :=
  reindexSelect (orientGap b) (orientGap c) fun i =>
    (TermContext.normalize_color _ _).trans (m.arrowColors x i)

theorem algebraApp_hasInputs (x : VertexString d.Node) (i : x.Gap) :
    HasInputs (m.algebraApp x) (orientGap c i) [orientGap b i] :=
  reindex_hasInputs ..

def algebraComparison :
    AlgebraDiagram.Indexing.Map j
      ((d.algebraIndex b).into R.preservesSlots.toPreservesCuts) (e.algebraIndex c) where
  app := m.algebraApp
  active _ := reindex_active _ _ _
  nat f := by
    apply HasInputs.same
    intro i
    obtain ⟨i, rfl⟩ := (orientGap c).surjective i
    exact ⟨_, (m.algebraApp_hasInputs _ i).final (m.preservesInputs (algebraIndex_map b f i)),
      (algebraIndex_map c (f.relabel j) i).initial (m.algebraApp_hasInputs _)⟩
  fst p := by
    apply HasInputs.same
    intro i
    obtain ⟨i, rfl⟩ := (orientGap c).surjective i
    exact ⟨_, (algebraIndex_fst c (p.relabel j) i).final (m.algebraApp_hasInputs _ _),
      (m.algebraApp_hasInputs _ i).final (m.preservesInputsOne (algebraIndex_fst b p i))⟩
  snd p := by
    apply HasInputs.same
    intro i
    obtain ⟨i, rfl⟩ := (orientGap c).surjective i
    exact ⟨_, (algebraIndex_snd c (p.relabel j) i).final (m.algebraApp_hasInputs _ _),
      (m.algebraApp_hasInputs _ i).final (m.preservesInputsOne (algebraIndex_snd b p i))⟩

theorem algebraComparison_isEqToHom (h : b = c) (x : VertexString d.Node) :
    IsEqToHom (m.algebraComparison.app x) := by
  subst c
  refine isEqToHom_hasInputs (r := fun i => i) (fun _ _ h => h) ?_ (m.algebraComparison.active x)
  intro i
  obtain ⟨i, rfl⟩ := (orientGap b).surjective i
  exact m.algebraApp_hasInputs x i

variable {k : d.SideIndex b} {t : e.SideIndex c}
    (h : ∀ p, s (moduleSlot b k p) = moduleSlot c t (j p))

def moduleApp (x : VertexString d.Node) :
    R.functor.obj ((d.moduleIndex b k).obj x) ⟶ (e.moduleIndex c t).obj (x.relabel j) :=
  reindexSelect (orientSlot b) (orientSlot c) fun i => by
    refine (TermContext.normalize_color _ _).trans ?_
    change s (((d.moduleIndex b k).obj x).color (orientSlot b i)) =
      ((e.moduleIndex c t).obj (x.relabel j)).color (orientSlot c i)
    cases i using Fin.lastCases with
    | last =>
      erw [orientSlot_last, orientSlot_last, moduleIndex_top, moduleIndex_top, h]
      rfl
    | cast i =>
      erw [orientSlot_cast, orientSlot_cast, gapSlot, gapSlot, moduleIndex_cast, moduleIndex_cast]
      exact m.arrowColors x i

theorem moduleApp_hasInputs (x : VertexString d.Node) (i : x.Pos) :
    HasInputs (m.moduleApp h x) (orientSlot c i) [orientSlot b i] :=
  reindex_hasInputs ..

def moduleComparison :
    ModuleDiagram.Indexing.Map m.algebraComparison
      ((d.moduleIndex b k).into R.preservesSlots.toPreservesCuts) (e.moduleIndex c t) where
  app := m.moduleApp h
  active _ := reindex_active _ _ _
  nat f := by
    apply HasInputs.same
    intro i
    obtain ⟨i, rfl⟩ := (orientSlot c).surjective i
    exact ⟨_, (m.moduleApp_hasInputs h _ i).final (m.preservesInputs (moduleIndex_map b _ f i)),
      (moduleIndex_map c _ (f.relabel j) i).initial (m.moduleApp_hasInputs h _)⟩
  fst {x _ _} p := by
    apply HasInputs.same
    intro i
    obtain ⟨i, rfl⟩ := (orientGap c).surjective i
    have z := m.moduleApp_hasInputs h x (p.gapFst i).castSucc
    erw [orientSlot_cast, orientSlot_cast] at z
    exact ⟨_, (moduleIndex_fst c t (p.relabel j) i).final z,
      (m.algebraApp_hasInputs _ i).final (m.preservesInputsOne (moduleIndex_fst b k p i))⟩
  snd p := by
    apply HasInputs.same
    intro i
    obtain ⟨i, rfl⟩ := (orientSlot c).surjective i
    exact ⟨_,
      (moduleIndex_snd_all c t (p.relabel j) i).final (m.moduleApp_hasInputs h _ _),
      (m.moduleApp_hasInputs h _ i).final (m.preservesInputsOne (moduleIndex_snd_all b k p i))⟩

theorem moduleComparison_iso (x : VertexString d.Node) : IsIso ((m.moduleComparison h).app x) := by
  change IsIso (m.moduleApp h x)
  unfold moduleApp
  exact reindex_iso ..

theorem moduleComparison_isEqToHom (g : b = c) (x : VertexString d.Node) :
    IsEqToHom ((m.moduleComparison h).app x) := by
  subst c
  refine isEqToHom_hasInputs (r := fun i => i) (fun _ _ h => h) ?_ ((m.moduleComparison h).active x)
  intro i
  obtain ⟨i, rfl⟩ := (orientSlot b).surjective i
  exact m.moduleApp_hasInputs h x i

theorem moduleComparison_isEqToHom_one (p : d.Node) :
    IsEqToHom ((m.moduleComparison h).app (one p)) := by
  refine isEqToHom_hasInputs (r := fun i => i) (fun _ _ h => h) ?_ ((m.moduleComparison h).active _)
  intro i
  obtain ⟨i, rfl⟩ := (orientSlot c).surjective i
  have a := m.moduleApp_hasInputs h (one p) i
  have g : (orientSlot b i : Fin 1) = orientSlot c i := Subsingleton.elim (α := Fin 1) _ _
  erw [g] at a
  exact a

theorem algebraComparison_isEqToHom_singleEdge (p q : d.Node) :
    IsEqToHom (m.algebraComparison.app tune⟦p, q⟧) := by
  refine isEqToHom_hasInputs (r := fun i => i) (fun _ _ h => h) ?_ (m.algebraComparison.active _)
  intro i
  obtain ⟨i, rfl⟩ := (orientGap c).surjective i
  have a := m.algebraApp_hasInputs tune⟦p, q⟧ i
  have g : (orientGap b i : Fin 1) = orientGap c i := Subsingleton.elim _ _
  erw [g] at a
  exact a

end PreservesStrings

namespace Change

variable (f : d.Change e) (b : Bool)

def sideIndex : (b : Bool) → d.SideIndex b → e.SideIndex b
  | true => f.east
  | false => f.west

theorem moduleSlot_eq (k : d.SideIndex b) (p) :
    f.slot (moduleSlot b k p) = moduleSlot b (f.sideIndex b k) (f.node p) := by
  cases b <;> rfl

theorem preservesStrings : PreservesStrings f.wordMap.rename f.node b b where
  arrowColors _ _ := rfl
  words {x y r i l} h := by
    change ((r.term i).word ()).map f.wordMap.letter = _
    rw [h, List.map_map]
    cases b
    · simp only [flipList, Bool.cond_false, List.reverse_reverse]; rfl
    · rfl

abbrev algebraComparison := (f.preservesStrings b).algebraComparison

abbrev moduleComparison (k : d.SideIndex b) :=
  (f.preservesStrings b).moduleComparison (f.moduleSlot_eq b k)

theorem algebraComparison_isEqToHom (x) : IsEqToHom ((f.algebraComparison b).app x) :=
  (f.preservesStrings b).algebraComparison_isEqToHom rfl x

theorem moduleComparison_isEqToHom (k : d.SideIndex b) (x) :
    IsEqToHom ((f.moduleComparison b k).app x) :=
  (f.preservesStrings b).moduleComparison_isEqToHom _ rfl x

end Change

namespace Reverse

variable (r : d.Reverse e)

theorem preservesStrings : PreservesStrings r.rename r.node false true where
  arrowColors x i := by
    change Slot.arrow (r.node (x.color i.rev.rev.castSucc)) (r.node (x.color i.rev.rev.succ)) =
      Slot.arrow _ _
    erw [Fin.rev_rev]
    rfl
  words {x y f i l} h := by
    change ((f.term i).word ()).reverse.map r.letter = _
    rw [h, ← List.map_reverse, List.map_map]
    rfl

abbrev algebraComparison := r.preservesStrings.algebraComparison

end Reverse
end SplitSeam

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

universe v v' u u'
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {V W Z : Type} {A A' : AlgebraDiagram.Indexing V J} {B : AlgebraDiagram.Indexing W J}
  {i : V → W} {a : AlgebraDiagram.Indexing.Map i A B}
  {X : ModuleDiagram.Indexing A} {Y : ModuleDiagram.Indexing B}

theorem AlgebraDiagram.Indexing.into_eq (A : AlgebraDiagram.Indexing V J)
    {F G : J ⥤ K} {s : PreservesCuts F} {t : PreservesCuts G} (h : F = G) :
    A.into s = A.into t := by subst h; rfl

namespace ModuleDiagram.Indexing

def retag (X : ModuleDiagram.Indexing A) (e : A = A') :
    ModuleDiagram.Indexing A' where
  obj := X.obj
  map := X.map
  active := X.active
  map_id := X.map_id
  map_comp := X.map_comp
  fst {_ l _} p := (congrArg (·.obj l) e) ▸ (X.fst p)
  snd := X.snd
  cuts := by subst e; exact X.cuts
  nat := by subst e; exact X.nat
  coassoc := by subst e; exact X.coassoc
  start := X.start

def Map.replaceApp (u : Indexing.Map a X Y)
    (P : ∀ x, X.obj x ⟶ Y.obj (x.relabel i))
    (e : ∀ x, u.app x = P x) :
    Indexing.Map a X Y where
  app := P
  active _ := by rw [← e]; exact u.active _
  nat f := by rw [← e,← e]; exact u.nat f
  fst p := by rw [← e]; exact u.fst p
  snd p := by rw [← e,← e]; exact u.snd p

end ModuleDiagram.Indexing

variable {x y z : J} {g : y ⟶ z}

namespace IsEqToHom

omit [HasProjections J]

def finish (h : IsEqToHom g) (f : x ⟶ y) : x ⟶ z :=
  h.choose ▸ f

theorem finish_eq (h : IsEqToHom g) (f : x ⟶ y) :
    f ≫ g = h.finish f := by
  obtain ⟨rfl, rfl⟩ := h
  exact comp_id _

end IsEqToHom

def compAtLength (f : x ⟶ y) (g : y ⟶ z) (n : ℕ) (h : n = 0 → IsEqToHom g) :
    x ⟶ z :=
  if e : n = 0 then (h e).finish f else f ≫ g

omit [HasProjections J] in
theorem compAtLength_eq (f : x ⟶ y) (g : y ⟶ z) (n : ℕ) (h : n = 0 → IsEqToHom g) :
    f ≫ g = compAtLength f g n h := by
  unfold compAtLength
  split
  · exact IsEqToHom.finish_eq ..
  · rfl

namespace SplitSeam.PreservesStrings

variable {d e : SplitSeam.{0}} {s : d.Slot → e.Slot} {R : SubstitutionMap s}
  {j : d.Node → e.Node} {b c : Bool}
  (m : PreservesStrings R j b c)

theorem moduleComparison_vertex_isEqToHom {k : d.SideIndex b} {t : e.SideIndex c}
    (h : ∀ p, s (moduleSlot b k p) = moduleSlot c t (j p))
    (x : VertexString d.Node) (g : x.n = 0) :
    IsEqToHom ((m.moduleComparison h).app x) := by
  induction x using snocInduction with
  | one p => exact m.moduleComparison_isEqToHom_one h p
  | more => contradiction

variable {F : TermContext d.Slot ⥤ J} {G : TermContext e.Slot ⥤ J}
    (U : PreservesCuts F) (V : PreservesCuts G)
    (α : F ⟶ R.functor ⋙ G)
    (ha : ∀ x, Active (α.app x))

def algebraMap :
    AlgebraDiagram.Indexing.Map j ((d.algebraIndex b).into U) ((e.algebraIndex c).into V) :=
  ((d.algebraIndex b).whisker U (R.preservesSlots.toPreservesCuts.comp V) α ha).comp
    (m.algebraComparison.into V)

/-- Chamber comparison through the rename. -/
def moduleMap {k : d.SideIndex b} {t : e.SideIndex c}
    (h : ∀ p, s (moduleSlot b k p) = moduleSlot c t (j p)) :
    ModuleDiagram.Indexing.Map (m.algebraMap U V α ha) ((d.moduleIndex b k).into U)
      ((e.moduleIndex c t).into V) :=
  (((d.moduleIndex b k).whisker U (R.preservesSlots.toPreservesCuts.comp V) α ha).comp
    ((m.moduleComparison h).into V)).replaceApp
    (fun x => compAtLength (α.app ((d.moduleIndex b k).obj x))
        (G.map ((m.moduleComparison h).app x)) x.n
      (fun p => (m.moduleComparison_vertex_isEqToHom h x p).map G))
    (fun _ => compAtLength_eq ..)

theorem moduleMap_app {k : d.SideIndex b} {t : e.SideIndex c}
    (h : ∀ p, s (moduleSlot b k p) = moduleSlot c t (j p)) (x) :
    (m.moduleMap U V α ha h).app x =
      α.app ((d.moduleIndex b k).obj x) ≫ G.map ((m.moduleComparison h).app x) :=
  (compAtLength_eq ..).symm

end SplitSeam.PreservesStrings

end

end OAI.CategoryTheory.DG

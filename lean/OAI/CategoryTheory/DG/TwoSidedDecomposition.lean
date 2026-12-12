import OAI.CategoryTheory.DG.ModuleRelabeling

/-!
The two projections of a doubled module string are compatible with cuts and changes of seam.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace SplitSeam.Bundle

variable {C : Type} [WordGrammar C] {d : SplitSeam.{0}} {p : C → TermContext d.Slot}
  {x y : TermContext C}

variable (b : d.Bundle p)

/-- The edge of a slot. -/
abbrev InputEdge (x : TermContext C) := (i : x.Pos) × Edge (x.color i)

abbrev InputEdge.letter (n : InputEdge x) : Letter x := .var n.1 n.2

/-- Passage from source slots + edges to positions in bundle. -/
def positionEquiv : InputEdge x ≃ (b.functor.obj x).Pos :=
  (Equiv.sigmaCongrRight (fun i : x.Pos => b.edge (x.color i))).trans
    (x.blocksEquiv p)

theorem positionEquiv_color (n : InputEdge x) :
    ((b.functor.obj x).color (b.positionEquiv n)).endpoints = (arc n.2).map b.vertex :=
  (congrArg Slot.endpoints (x.color_block p _ _)).trans (b.arcs _ _)

theorem positionEquiv_lt {m n : InputEdge x} (h : m.1 < n.1) :
    b.positionEquiv m < b.positionEquiv n :=
  TermContext.Blocks.lt _ _ _ h _ _

theorem mapSymbol_letters (l : List (InputEdge x)) :
    b.mapWord (l.map InputEdge.letter) =
    l.map (fun n => .var (b.positionEquiv n) ()) := by
  induction l with
  | nil => rfl
  | cons n l ih => exact congrArg (List.cons _) ih

theorem hasInputs {f : x ⟶ y} {α : Type} {l : List α} {r : α → InputEdge x}
    {n : InputEdge y}
    (h : (f.term n.1).word n.2 = l.map (fun a => (r a).letter)) :
    HasInputs (b.functor.map f) (b.positionEquiv n) (l.map (b.positionEquiv ∘ r)) := by
  unfold HasInputs
  refine (b.arrow_place f _ _).trans ?_
  change b.mapWord ((f.term n.1).word n.2) = _
  rw [h]
  change b.mapWord (l.map (InputEdge.letter ∘ r)) = _
  rw [← List.map_map, b.mapSymbol_letters, List.map_map, List.map_map]
  rfl

theorem one_line {f : x ⟶ y} {m : InputEdge x} {n : InputEdge y}
    (h : (f.term n.1).word n.2 = [m.letter]) :
    HasInputs (b.functor.map f) (b.positionEquiv n) [b.positionEquiv m] :=
  b.hasInputs (l := [m]) (r := id) h

end SplitSeam.Bundle

namespace SplitSeam.Pair
open Bundle InputOrder

variable {d : SplitSeam.{0}} (k : d.Pair)
  {X Y : OrderedContext (PathColor d.Node)}

abbrev viaSeam : OrderedContext (PathColor d.Node) ⥤ TermContext d.Slot :=
  PathColor.seam d.toSeam ⋙ k.functor

theorem viaSeam_preservesCuts : PreservesCuts k.viaSeam :=
  (PathColor.seam_preservesSlots _).toPreservesCuts.comp k.preservesCuts

/-- Position of a chord slot in the bundle. -/
def pathPos (X : OrderedContext (PathColor d.Node)) (i : X.obj.Pos) :
    (k.viaSeam.obj X).Pos :=
  k.bundle.positionEquiv (x := (PathColor.seam d.toSeam).obj X) ⟨i, ()⟩

theorem pathPos_mono : StrictMono (k.pathPos X) :=
  fun _ _ h => k.bundle.positionEquiv_lt h

theorem pathPos_onto : Function.Surjective (k.pathPos X) := by
  intro i
  obtain ⟨⟨j, e⟩, rfl⟩ :=
    k.bundle.positionEquiv (x := (PathColor.seam d.toSeam).obj X) |>.surjective i
  exact ⟨j, rfl⟩

theorem pathPos_color (X : OrderedContext (PathColor d.Node)) (i : X.obj.Pos) :
    (k.viaSeam.obj X).color (k.pathPos X i) = (d.pathColor.obj X).color i :=
  Slot.endpoints_injective (k.bundle.positionEquiv_color _)

theorem viaSeam_hasInputs (f : X ⟶ Y) (i : Y.obj.Pos) :
    HasInputs (k.viaSeam.map f) (k.pathPos Y i) ((order (f.hom.term i)).map (k.pathPos X)) := by
  let r : X.obj.Pos → InputEdge ((PathColor.seam d.toSeam).obj X) :=
    fun j => ⟨j, ()⟩
  exact k.bundle.hasInputs (r := r) (PathColor.seam_word _ f i)

private def slide (X : OrderedContext (PathColor d.Node)) :
    k.viaSeam.obj X ⟶ d.pathColor.obj X :=
  TermContext.select _ _ _ k.pathPos_mono.injective (k.pathPos_color X)

private theorem slide_hasInputs (i : X.obj.Pos) :
    HasInputs (k.slide X) i [k.pathPos X i] :=
  HasInputs.select ..

/-- Bridge to the direct chord inclusion. -/
def compareInclusions : k.viaSeam ⟶ d.pathColor where
  app := k.slide
  naturality X Y f := by
    apply HasInputs.same
    intro i
    refine ⟨_, (k.slide_hasInputs i).final (k.viaSeam_hasInputs f i), ?_⟩
    have h : HasInputs (d.pathColor.map f) i ((order (f.hom.term i)).map id) := by
      rw [List.map_id]
      exact d.hasInputs_pathColor ..
    exact h.initial fun j => k.slide_hasInputs j

theorem compareInclusions_hasInputs (X : OrderedContext (PathColor d.Node)) (i : X.obj.Pos) :
    HasInputs (k.compareInclusions.app X) i [k.pathPos X i] :=
  k.slide_hasInputs i

theorem isEqToHom (X : OrderedContext (PathColor d.Node)) :
    IsEqToHom (k.compareInclusions.app X) := by
  apply IsEqToHom.of_projects
  · exact TermContext.projects_select _ k.pathPos_mono _
  · intro j
    obtain ⟨i, rfl⟩ := k.pathPos_onto j
    exact ⟨i, ((k.compareInclusions_hasInputs _ i).wire _).mpr (List.mem_singleton.mpr rfl)⟩

theorem viaSeam_eq : k.viaSeam = d.pathColor :=
  IsEqToHom.equal k.isEqToHom

abbrev mixedArrow :=
  d.toSeam.double.into k.preservesCuts

abbrev mixed :=
  d.toSeam.palindrome.into k.preservesCuts

def unpair :
    AlgebraDiagram.Indexing.Unpair k.mixedArrow (d.algebraIndex true) (d.algebraIndex false) :=
  ((PathColor.unpair _).into d.pathColor_preservesSlots.toPreservesCuts).pre
    ((PathColor.double _).whisker k.viaSeam_preservesCuts d.pathColor_preservesSlots.toPreservesCuts
      k.compareInclusions (fun X => (k.isEqToHom X).active))
    (fun _ => k.isEqToHom _)

def arrowLeg (x : VertexString d.Node) : (b : Bool) →
    k.mixedArrow.obj x ⟶ (d.algebraIndex b).obj x
  | true => k.unpair.west x
  | false => k.unpair.east x

end SplitSeam.Pair

namespace VertexString

def doubledGap {V : Type} (x : VertexString V) (b : Bool) : x.Gap → x.palindrome.Gap :=
  cond b x.posGap x.negGap

end VertexString

namespace SplitSeam.Pair

variable {d : SplitSeam.{0}} (k : d.Pair)

def arrowPos (x : VertexString d.Node) (b : Bool) (i : x.Gap) :
    (k.mixedArrow.obj x).Pos :=
  k.pathPos ((PathColor.double _).obj x) (x.doubledGap b i)

theorem arrowLeg_hasInputs (x : VertexString d.Node) (b : Bool) (i : x.Gap) :
    HasInputs (k.arrowLeg x b) i [k.arrowPos x b i] := by
  cases b
  · have h := d.hasInputs_pathColor (PathColor.toMinus x) i
    rw [PathColor.toMinus_order] at h
    exact h.final (k.compareInclusions_hasInputs _ _)
  · have h := d.hasInputs_pathColor (PathColor.toPlus x) i
    rw [PathColor.toPlus_order] at h
    exact h.final (k.compareInclusions_hasInputs _ _)

end SplitSeam.Pair

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace VertexString
open SplitSeam.Bundle SplitSeam.ModuleStrings

variable {s : Seam.{0}}

def palindromeEdge (x : VertexString s.Node) (b : Bool) :
    x.Pos → InputEdge x.palindrome.barContext :=
  Fin.lastCases ⟨x.palindrome.top, x.palindrome.endEdge b⟩ fun i =>
    ⟨(x.doubledGap b i).castSucc, x.palindrome.gapEdge _⟩

variable {x y l r : VertexString s.Node}

theorem palindromeEdge_cast (b : Bool) (i : x.Gap) :
    x.palindromeEdge b i.castSucc = ⟨(x.doubledGap b i).castSucc, x.palindrome.gapEdge _⟩ := by
  rw [palindromeEdge, Fin.lastCases_castSucc]

theorem palindromeEdge_top (x : VertexString s.Node) (b : Bool) :
    x.palindromeEdge b x.top = ⟨x.palindrome.top, x.palindrome.endEdge b⟩ := by
  rw [palindromeEdge]; erw [Fin.lastCases_last]

theorem palindromeEdge_mono (x : VertexString s.Node) (b : Bool) :
    StrictMono (fun i => (x.palindromeEdge b i).1) := by
  have e : (fun i => (x.palindromeEdge b i).1) = upLast (x.doubledGap b) := by
    funext i
    cases i using Fin.lastCases with
    | last => erw [palindromeEdge_top,upLast_last]
    | cast => erw [palindromeEdge_cast,upLast_cast]
  rw [e]
  apply upLast_mono
  cases b
  · exact negGap_strict
  · exact posGap_strict

private theorem castEdge_bij {C : Type} [WordGrammar C] {c d : C} (e : c = d) :
    Function.Bijective (castEdge e) := by
  subst d; exact Function.bijective_id

theorem palindromeEdge_onto (n : InputEdge x.palindrome.barContext) :
    ∃ b i, x.palindromeEdge b i = n := by
  obtain ⟨j, e⟩ := n
  change Fin (x.palindrome.n+1) at j
  cases j using Fin.lastCases with
  | last =>
    obtain ⟨b, rfl⟩ := (castEdge_bij x.palindrome.barContext_top.symm).2 e
    exact ⟨b, _, palindromeEdge_top ..⟩
  | cast j =>
    obtain ⟨_, rfl⟩ := (castEdge_bij (x.palindrome.barContext_gap j).symm).2 e
    by_cases h : j ∈ Set.range x.posGap
    · obtain ⟨i, rfl⟩ := h
      exact ⟨true, i.castSucc, palindromeEdge_cast _ _⟩
    · have : j ∈ Set.range x.negGap := by rw [negGap_compl]; exact h
      obtain ⟨i, rfl⟩ := this
      exact ⟨false, i.castSucc, palindromeEdge_cast _ _⟩

theorem palindromeEdge_ne (i j : x.Pos) :
    x.palindromeEdge false i ≠ x.palindromeEdge true j := by
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · erw [palindromeEdge_top, palindromeEdge_top]
    intro e
    have h : x.palindrome.endEdge false = x.palindrome.endEdge true := by simpa using e
    exact Bool.false_ne_true ((castEdge_bij _).1 h)
  · erw [palindromeEdge_top, palindromeEdge_cast]
    exact fun e => (Fin.castSucc_lt_last _).ne' (congrArg Sigma.fst e)
  · erw [palindromeEdge_cast, palindromeEdge_top]
    exact fun e => (Fin.castSucc_lt_last _).ne (congrArg Sigma.fst e)
  · rename_i i j
    erw [palindromeEdge_cast, palindromeEdge_cast]
    intro e
    have h : i.val = x.n + j.val := congrArg (fun n => n.1.val) e
    omega

private theorem doubledGap_fst (p : CutAt x l r) (b : Bool) (i : l.Gap) :
    x.doubledGap b (orientGap b (p.gapFst i)) =
      p.palindromeFst.gap (l.doubledGap b (orientGap b i)) := by
  cases b
  · have h := p.negGap_fst i.rev
    rw [← p.backFst_eq, Fin.rev_rev] at h
    exact h
  · exact p.posGap_fst i

private theorem doubledGap_snd (p : CutAt x l r) (b : Bool) (i : r.Gap) :
    x.doubledGap b (orientGap b (p.gapSnd i)) =
      p.palindromeSnd.gap (r.doubledGap b (orientGap b i)) := by
  cases b
  · have h := p.negGap_snd i.rev
    rw [← p.backSnd_eq, Fin.rev_rev] at h
    exact h
  · exact p.posGap_snd i

abbrev doubledEdge (x : VertexString s.Node) (b : Bool) (i : x.Gap) :
    InputEdge (s.double.obj x) :=
  ⟨x.doubledGap b i, ()⟩

theorem palindromeEdge_fst (p : CutAt x l r) (b : Bool) (i : l.Gap) :
    let n := l.doubledEdge b (orientGap b i)
    ((s.palindrome.fst p).term n.1).word n.2 =
      [(x.palindromeEdge b (gapSlot b (p.gapFst i))).letter] := by
  rw [gapSlot, palindromeEdge_cast, doubledGap_fst]
  exact p.palindromeFst.toEdges_word _

theorem palindromeEdge_snd (p : CutAt x l r) (b : Bool) (i : r.Pos) :
    let n := r.palindromeEdge b (orientSlot b i)
    ((s.palindrome.snd p).term n.1).word n.2 =
      [(x.palindromeEdge b (orientSlot b (p.snd i))).letter] := by
  cases i using Fin.lastCases with
  | last =>
    erw [p.snd_top, orientSlot_last, orientSlot_last, palindromeEdge_top, palindromeEdge_top]
    exact p.palindromeSnd.toBar_top p.palindromeEnds _
  | cast i =>
    erw [orientSlot_cast, orientSlot_cast b (p.gapSnd i), gapSlot, gapSlot, palindromeEdge_cast,
        palindromeEdge_cast, doubledGap_snd]
    exact p.palindromeSnd.toBar_gap p.palindromeEnds _

private theorem palindromeEdge_orientSlot_cast (b : Bool) (i : x.Gap) :
    (x.palindromeEdge b (orientSlot b i.castSucc)).letter =
      x.palindrome.gapLetter (x.doubledGap b (orientGap b i)) := by
  rw [orientSlot_cast, gapSlot, palindromeEdge_cast]

private theorem palindromeEdge_orientSlot_last (x : VertexString s.Node) (b : Bool) :
    (x.palindromeEdge b (orientSlot b x.top)).letter =
      x.palindrome.endLetter b := by
  erw [orientSlot_last, palindromeEdge_top]

theorem palindromeEdge_map (f : VertexString.ActiveMap true x y) (b : Bool) (i : y.Pos) :
    let n := y.palindromeEdge b (orientSlot b i)
    ((s.palindrome.map f).term n.1).word n.2 =
      (flipList b (f.inputSlots i)).map fun j => (x.palindromeEdge b (orientSlot b j)).letter := by
  cases i using Fin.lastCases with
  | last =>
    erw [orientSlot_last, palindromeEdge_top, f.inputSlots_top]
    refine (Seam.palindrome_end f b).trans ?_
    cases b <;>
      simp only [flipList, Bool.cond_false, Bool.cond_true, List.reverse_append,
          List.reverse_singleton,
        List.map_append, List.map_singleton, palindromeEdge_orientSlot_last,
        ← List.map_reverse, List.map_map, Function.comp_def, palindromeEdge_orientSlot_cast] <;> rfl
  | cast i =>
    rw [orientSlot_cast, gapSlot, palindromeEdge_cast, f.inputSlots_cast]
    cases b
    · refine (Seam.palindrome_negGap f i.rev).trans ?_
      simp only [Fin.rev_rev, flipList, Bool.cond_false, ← List.map_reverse,
        List.map_map, Function.comp_def, palindromeEdge_orientSlot_cast]
      rfl
    · refine (Seam.palindrome_posGap f i).trans ?_
      simp only [flipList, Bool.cond_true, List.map_map, Function.comp_def,
          palindromeEdge_orientSlot_cast]
      rfl

end VertexString

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace SplitSeam.Pair
open Bundle ModuleStrings

variable {d : SplitSeam.{0}} (k : d.Pair)
    {x y l r : VertexString d.Node}

def sideIndex : (b : Bool) → d.SideIndex b
  | true => k.east
  | false => k.west

def modulePos (x : VertexString d.Node) (b : Bool) (i : x.Pos) :
    (k.mixed.obj x).Pos :=
  k.bundle.positionEquiv (x.palindromeEdge b i)

theorem modulePos_mono (b : Bool) : StrictMono (k.modulePos x b) :=
  fun _ _ h => k.bundle.positionEquiv_lt (x.palindromeEdge_mono b h)

theorem modulePos_compl (x : VertexString d.Node) :
    Set.range (k.modulePos x false) = (Set.range (k.modulePos x true))ᶜ := by
  apply Set.ext
  intro i
  obtain ⟨n, rfl⟩ := (k.bundle.positionEquiv (x := x.palindrome.barContext)).surjective i
  rw [Set.mem_compl_iff]
  constructor
  · exact fun ⟨u, h⟩ ⟨v, j⟩ => (VertexString.palindromeEdge_ne u v)
      (k.bundle.positionEquiv.injective (h.trans j.symm))
  · intro h
    obtain ⟨_|_,j,rfl⟩ := VertexString.palindromeEdge_onto n
    · exact ⟨_, rfl⟩
    · exact (h ⟨_, rfl⟩).elim

private theorem arc_cast {C : Type} [WordGrammar C] {a b : C} (e : a = b) (i : Edge a) :
    arc (castEdge e i) = arc i := by
  subst e; rfl

theorem modulePos_color (x : VertexString d.Node) (b : Bool) (i : x.Pos) :
    (k.mixed.obj x).color (k.modulePos x b i) =
      ((d.moduleIndex b (k.sideIndex b)).obj x).color i := by
  apply Slot.endpoints_injective
  refine (k.bundle.positionEquiv_color _).trans ?_
  cases i using Fin.lastCases with
  | last =>
    erw [VertexString.palindromeEdge_top, moduleIndex_top, endEdge, arc_cast]
    have a : x.palindrome.color x.palindrome.top = x.color x.top := x.posIndex_color x.top
    have c : x.palindrome.color 0 = x.color x.top := by rw [← x.negIndex_top,x.negIndex_color]
    cases b
    · exact DirectedEdge.ext rfl (congrArg Vertex.node c)
    · exact DirectedEdge.ext (congrArg Vertex.node a) rfl
  | cast i =>
    erw [VertexString.palindromeEdge_cast, moduleIndex_cast, gapEdge, arc_cast]
    cases b
    · exact congrArg (Slot.endpoints ∘ d.pathColorSlot) (PathColor.negGap_color i)
    · exact congrArg (Slot.endpoints ∘ d.pathColorSlot) (PathColor.posGap_color i)

def moduleLeg (x : VertexString d.Node) (b : Bool) :
    k.mixed.obj x ⟶ ((d.moduleIndex b (k.sideIndex b)).obj x) :=
  TermContext.select _ _ _ (k.modulePos_mono b).injective (k.modulePos_color x b)

theorem moduleLeg_hasInputs (x : VertexString d.Node) (b : Bool) (i : x.Pos) :
    HasInputs (k.moduleLeg x b) i [k.modulePos x b i] :=
  HasInputs.select ..

theorem moduleLeg_cuts (x : VertexString d.Node) :
    Cuts (k.moduleLeg x true) (k.moduleLeg x false) :=
  ⟨TermContext.projects_select _ (k.modulePos_mono _) _, TermContext.projects_select _
      (k.modulePos_mono _) _,
    by erw [moduleLeg,moduleLeg,TermContext.select_live,TermContext.select_live]; exact k.modulePos_compl _⟩

theorem moduleLeg_map (f : VertexString.ActiveMap true x y) (b : Bool) :
    k.mixed.map f ≫ k.moduleLeg y b =
      k.moduleLeg x b ≫ (d.moduleIndex b (k.sideIndex b)).map f := by
  apply HasInputs.same
  intro i
  obtain ⟨i, rfl⟩ := (orientSlot b).surjective i
  refine ⟨_, (k.moduleLeg_hasInputs _ _ _).final ?_,
    (moduleIndex_map _ _ _ _).initial (u := k.modulePos x b ∘ orientSlot b)
      (fun j => k.moduleLeg_hasInputs _ _ _)⟩
  exact k.bundle.hasInputs (r := x.palindromeEdge b ∘ orientSlot b)
    (VertexString.palindromeEdge_map f b i)

theorem moduleLeg_fst (p : CutAt x l r) (b : Bool) :
    k.moduleLeg x b ≫ (d.moduleIndex b (k.sideIndex b)).fst p =
      k.mixed.fst p ≫ k.arrowLeg l b := by
  apply HasInputs.same

  intro i
  obtain ⟨i, rfl⟩ := (orientGap b).surjective i
  exact ⟨_, (moduleIndex_fst b _ p i).final (k.moduleLeg_hasInputs _ _ _),
    (k.arrowLeg_hasInputs _ _ _).final (k.bundle.one_line (VertexString.palindromeEdge_fst p b i))⟩

theorem moduleLeg_snd (p : CutAt x l r) (b : Bool) :
    k.moduleLeg x b ≫ (d.moduleIndex b (k.sideIndex b)).snd p =
      k.mixed.snd p ≫ k.moduleLeg r b := by
  apply HasInputs.same
  intro i
  obtain ⟨i, rfl⟩ := (orientSlot b).surjective i
  exact ⟨_, (moduleIndex_snd_all b _ p i).final (k.moduleLeg_hasInputs _ _ _),
    (k.moduleLeg_hasInputs _ _ _).final (k.bundle.one_line (VertexString.palindromeEdge_snd p b i))⟩

def «unfold» :
    ModuleDiagram.Indexing.Unpair k.unpair k.mixed (d.moduleIndex true k.east)
      (d.moduleIndex false k.west) where
  west x := k.moduleLeg x true
  east x := k.moduleLeg x false
  cuts x := k.moduleLeg_cuts x
  nat f := ⟨k.moduleLeg_map f true, k.moduleLeg_map f false⟩
  grid p := ⟨k.moduleLeg_fst p true, k.moduleLeg_snd p true,
    k.moduleLeg_fst p false, k.moduleLeg_snd p false⟩

end SplitSeam.Pair

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace SplitSeam.Pair

variable {d e : SplitSeam.{0}} (k : d.Pair) (l : e.Pair)

private theorem block_val {m : ℕ} {n n' : Fin m → ℕ}
    (h : n = n') (i : Fin m) {a : Fin (n i)} {b : Fin (n' i)} (e : a.val = b.val) :
    (TermContext.Blocks.equiv n ⟨i, a⟩).val = (TermContext.Blocks.equiv n' ⟨i, b⟩).val := by
  subst h
  rw [Fin.ext e]

private theorem edge_cast {c d' : d.toSeam.Color} (h : c = d') (p) :
    (k.edge _ (castEdge h p)).val = (k.edge _ p).val := by
  subst d'; rfl

theorem modulePos_relabel (j : d.Node → e.Node) (x) (b) (i) :
    (k.modulePos x b i).val = (l.modulePos (x.relabel j) b i).val := by
  have h : (fun i => (k.block (x.palindrome.barContext.color i)).len) =
      (fun i => (l.block ((x.relabel j).palindrome.barContext.color i)).len) := by
    funext i
    cases i using Fin.lastCases with
    | last => erw [VertexString.barContext_top,VertexString.barContext_top]; rfl
    | cast => erw [VertexString.barContext_gap,VertexString.barContext_gap]; rfl
  unfold modulePos
  cases i using Fin.lastCases with
  | last =>
    erw [VertexString.palindromeEdge_top, VertexString.palindromeEdge_top]
    refine block_val h x.palindrome.top ?_
    erw [edge_cast k, edge_cast l]
    rfl
  | cast i =>
    erw [VertexString.palindromeEdge_cast, VertexString.palindromeEdge_cast]
    refine block_val h (x.doubledGap b i).castSucc ?_
    erw [edge_cast k, edge_cast l]
    rfl

end SplitSeam.Pair

namespace SplitSeam.Change

variable {d e : SplitSeam.{0}}

private theorem match_shift {x₀ x₁ y₀ y₁ : TermContext e.Slot} {f : x₀ ⟶ y₀} {g : x₁ ⟶ y₁}
    (a : x₀ = x₁) (b : y₀ = y₁)
    (p : y₀.Pos → x₀.Pos) (q : y₁.Pos → x₁.Pos)
    (hp : ∀ i, HasInputs f i [p i]) (hq : ∀ i, HasInputs g i [q i])
    (h : ∀ i j, i.val = j.val → (p i).val = (q j).val) :
    f ≫ eqToHom b = eqToHom a ≫ g := by
  subst a b
  rw [eqToHom_refl, comp_id, eqToHom_refl, id_comp]
  apply HasInputs.same
  intro i
  exact ⟨_, hp i, (Fin.ext (h i i rfl)).symm ▸ (hq i)⟩

variable (f : d.Change e) (k : d.Pair) (l : e.Pair)

theorem shift_joint (x : VertexString d.Node) (b)
    (d' : f.wordMap.rename.functor.obj (k.mixed.obj x) = l.mixed.obj (x.relabel f.node))
    (b' : _) :
    f.wordMap.rename.functor.map (k.moduleLeg x b) ≫ eqToHom b' =
      eqToHom d' ≫ l.moduleLeg (x.relabel f.node) b := by
  apply match_shift d' b' (k.modulePos x b) _ _ (l.moduleLeg_hasInputs _ _)
  · intro i j h
    cases Fin.ext h
    exact k.modulePos_relabel ..
  · intro i
    exact ((f.preservesStrings true).words (k.moduleLeg_hasInputs x b i)).format

end SplitSeam.Change

end

end OAI.CategoryTheory.DG

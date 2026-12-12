import OAI.CategoryTheory.DG.OrientedStrings

/-!
The module indexing of a split seam is described by its input slots and their order along a string.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open SubstitutionSystem WordGrammar VertexString SplitSeam

namespace VertexString

variable {n m : ℕ}

def upLast (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.lastCases (Fin.last m) fun i => (f i).castSucc

theorem upLast_cast (f : Fin n → Fin m) (i) :
    upLast f i.castSucc = (f i).castSucc := Fin.lastCases_castSucc _

theorem upLast_last (f : Fin n → Fin m) :
    upLast f (Fin.last n) = Fin.last m := Fin.lastCases_last

theorem upLast_mono {f : Fin n → Fin m} (h : StrictMono f) :
    StrictMono (upLast f) := by
  intro i j
  cases i using Fin.lastCases with
  | last => exact fun hj => absurd hj (not_lt.mpr (Fin.le_last j))
  | cast i =>
    rw [upLast_cast]
    cases j using Fin.lastCases with
    | last => rw [upLast_last]; exact fun _ => Fin.castSucc_lt_last _
    | cast j => rw [upLast_cast]; exact fun k => h k

def gapSlot (b : Bool) (i : Fin n) : Fin (n+1) :=
  (orientGap b i).castSucc

@[elab_as_elim] theorem gapSlotCases (b : Bool) {motive : Fin (n+1) → Prop}
    (pod : ∀ i, motive (gapSlot b i)) (top : motive (Fin.last n))
    (j) : motive j := by
  cases j using Fin.lastCases with
  | last => exact top
  | cast j => obtain ⟨i,rfl⟩ := (orientGap b).surjective j; exact pod i

private theorem orientGapOrientGap_up (b : Bool) :
    Function.Involutive (upLast (n := n) (orientGap b)) := by
  intro i
  cases i using Fin.lastCases with
  | last => rw [upLast_last,upLast_last]
  | cast => rw [upLast_cast,upLast_cast,orientGap_orientGap]

def orientSlot (b : Bool) : Fin (n+1) ≃ Fin (n+1) :=
  ⟨upLast (orientGap b), _, orientGapOrientGap_up b, orientGapOrientGap_up b⟩

theorem orientSlot_cast (b : Bool) (i : Fin n) :
    orientSlot b i.castSucc = gapSlot b i := upLast_cast _ _

theorem orientSlot_last (b : Bool) :
    orientSlot b (Fin.last n) = Fin.last n := upLast_last _

theorem mono_orientGap {f : Fin n → Fin m} (b : Bool) (h : StrictMono f) :
    StrictMono fun i => orientGap b (f (orientGap b i)) := by
  cases b
  · intro i j h'
    change (f i.rev).rev < (f j.rev).rev
    rw [Fin.rev_lt_rev]
    exact h (Fin.rev_lt_rev.mpr h')
  · exact h

theorem steps_castSucc (i j : Fin (n+1)) :
    steps i.castSucc j.castSucc = (steps i j).map Fin.castSucc :=
  by
  symm
  exact map_steps_of _ rfl (fun _ _ _ => rfl)

theorem steps_castSucc_last (i : Fin (n+1)) :
    steps i.castSucc (Fin.last (n+1)) =
    (steps i (Fin.last _)).map Fin.castSucc ++ [Fin.last n] := by
  rw [← steps_castSucc, ← steps_one, append_steps (show i.castSucc ≤
        (Fin.last n).castSucc from Fin.le_last i)
    Fin.castSucc_lt_succ.le]
  rfl

end VertexString

namespace SplitSeam

abbrev SideIndex (d : SplitSeam.{0}) (b : Bool) := cond b d.East d.West

variable {d : SplitSeam.{0}} {x y l r : VertexString d.Node}

def moduleSlot : (b : Bool) → d.SideIndex b → d.Node → d.Slot
  | true => .east
  | false => .west

def anchorVertex : (b : Bool) → d.SideIndex b → d.Vertex
  | true => .right
  | false => .left

namespace ModuleStrings

open InputOrder

variable (b : Bool) (k : d.SideIndex b)

def moduleContext (x : VertexString d.Node) : TermContext d.Slot :=
  (⟨x.n+1, Fin.lastCases (moduleSlot b k x.finalColor)
    ((d.algebraIndex b).obj x).color⟩ : TermContext d.Slot).normalize

theorem moduleContext_cast (i : x.Gap) :
    (moduleContext b k x).color i.castSucc = ((d.algebraIndex b).obj x).color i :=
  (TermContext.normalize_color _ _).trans (@Fin.lastCases_castSucc x.n (fun _ => d.Slot)
    _ _ _)

theorem moduleContext_top :
    (moduleContext b k x).color x.top = moduleSlot b k x.finalColor :=
  (TermContext.normalize_color _ _).trans (@Fin.lastCases_last x.n (fun _ => d.Slot) _ _)

abbrev model := (pathIndex d).reg (anchorVertex b k)

def frame (x : VertexString d.Node) :
    Frame b (moduleContext b k x) ((model b k).obj (x.relabel Vertex.node)) where
  atPos := orientSlot b
  vertex i := by

    let X := x.relabel Vertex.node
    let a := anchorVertex b k
    change Fin (x.n+1) at i
    change ((moduleContext b k x).color (orientSlot b i)).endpoints =
      flipArc b ⟨(X.snoc a).color i.castSucc, (X.snoc a).color i.succ⟩
    cases i using Fin.lastCases with
    | cast i =>
      erw [color_snoc X a i.castSucc, color_snoc X a i.succ,
        orientSlot_cast, gapSlot, moduleContext_cast]
      exact (arrowFrame b x).vertex i
    | last =>
      change _ = flipArc b ⟨_, (X.snoc a).finalColor⟩
      erw [color_snoc X a x.top, finalColor_snoc X a,
        orientSlot_last, moduleContext_top]
      cases b <;> rfl

def moduleDiagramMap (f : VertexString.ActiveMap true x y) :
    moduleContext b k x ⟶ moduleContext b k y :=
  (frame b k x).lift (frame b k y) ((model b k).map (f.relabel _))

def moduleDiagramFst (p : CutAt x l r) :
    moduleContext b k x ⟶ (d.algebraIndex b).obj l :=
  (frame b k x).lift (arrowFrame b _) ((model b k).fst (p.relabel _))

def moduleDiagramSnd (p : CutAt x l r) :
    moduleContext b k x ⟶ moduleContext b k r :=
  (frame b k x).lift (frame b k r) ((model b k).snd (p.relabel _))

theorem preservesOrder_map (f : VertexString.ActiveMap true x y) :
    PreservesOrder (frame b k x) (frame b k y)
      (moduleDiagramMap b k f) ((model b k).map (f.relabel _)) :=
  Frame.preservesOrder _ _ _

theorem preservesOrder_fst (p : CutAt x l r) :
    PreservesOrder (frame b k x) (arrowFrame b _)
      (moduleDiagramFst b k p) ((model b k).fst (p.relabel _)) :=
  Frame.preservesOrder _ _ _

theorem preservesOrder_snd (p : CutAt x l r) :
    PreservesOrder (frame b k x) (frame b k r)
      (moduleDiagramSnd b k p) ((model b k).snd (p.relabel _)) :=
  Frame.preservesOrder _ _ _

theorem hasInputs_fst (p : CutAt x l r) (i : l.Gap) :
    HasInputs (moduleDiagramFst b k p) (orientGap b i) [gapSlot b (p.gapFst i)] := by
  let p' := (p.relabel Vertex.node).snoc (anchorVertex b k)
  have h := preservesOrder_fst b k p i
  change HasInputs (moduleDiagramFst b k p) (orientGap b i)
    ((flipList b
      (order (((PathColor.plus d.Vertex).fst p').hom.term i))).map (orientSlot b)) at h
  rw [PathColor.plus_fst, flipList_one, List.map_singleton] at h
  erw [← orientSlot_cast]
  exact h

private theorem snd_ext (p : CutAt x l r) (i : Fin (r.n+1)) :
    HasInputs (moduleDiagramSnd b k p) (orientSlot b i)
      [orientSlot b (((p.relabel Vertex.node).snoc (anchorVertex b k)).gapSnd i)] := by
  let p' := (p.relabel Vertex.node).snoc (anchorVertex b k)
  have h := preservesOrder_snd b k p i
  change HasInputs (moduleDiagramSnd b k p) (orientSlot b i)
    ((flipList b
      (order (((PathColor.plus d.Vertex).snd p').hom.term i))).map (orientSlot b)) at h
  rw [PathColor.plus_snd, flipList_one, List.map_singleton] at h
  exact h

theorem hasInputs_snd (p : CutAt x l r) (i : r.Gap) :
    HasInputs (moduleDiagramSnd b k p) (gapSlot b i) [gapSlot b (p.gapSnd i)] := by
  erw [← orientSlot_cast, ← orientSlot_cast]
  exact snd_ext b k p _

theorem hasInputs_snd_top (p : CutAt x l r) :
    HasInputs (moduleDiagramSnd b k p) r.top [x.top] := by
  have h := snd_ext b k p (Fin.last r.n)
  have e : ((p.relabel Vertex.node).snoc (anchorVertex b k)).gapSnd
      (Fin.last r.n) = Fin.last x.n :=
    Fin.ext p.size.symm
  erw [e, orientSlot_last, orientSlot_last] at h
  exact h

theorem cuts (p : CutAt x l r) :
    Cuts (moduleDiagramFst b k p) (moduleDiagramSnd b k p) := by
  apply (preservesOrder_fst b k p).cuts (preservesOrder_snd b k p) ((model b k).cuts _)
  · have h : StrictMono p.gapFst := fun _ _ hij => hij
    apply proj_of_hasInputs (fun i => gapSlot b (p.gapFst (orientGap b i))) (mono_orientGap b h)
    intro j
    obtain ⟨i, rfl⟩ := (orientGap b).surjective j
    erw [orientGap_orientGap]
    exact hasInputs_fst _ _ _ _
  · have h : StrictMono p.gapSnd := fun _ _ hij => Nat.add_lt_add_left hij _
    apply proj_of_hasInputs _ (upLast_mono (mono_orientGap b h))
    intro i
    change Fin (r.n+1) at i
    cases i using gapSlotCases b with
    | top => erw [upLast_last]; exact hasInputs_snd_top _ _ _
    | pod =>
      erw [gapSlot, upLast_cast, orientGap_orientGap]
      exact hasInputs_snd _ _ _ _

end ModuleStrings

open ModuleStrings

def moduleIndex (d : SplitSeam.{0}) (b : Bool) (k : d.SideIndex b) :
    ModuleDiagram.Indexing (d.algebraIndex b) where
  obj := moduleContext b k
  map := moduleDiagramMap b k
  active f := (preservesOrder_map b k f).active ((model b k).active _)
  map_id _ :=
    (preservesOrder_map b k _).ext (PreservesOrder.id _) ((model b k).map_id _)
  map_comp f g :=
    (preservesOrder_map b k _).ext ((preservesOrder_map b k f).comp (preservesOrder_map b k g))
      ((model b k).map_comp (f.relabel _) (g.relabel _))
  fst := moduleDiagramFst b k
  snd := moduleDiagramSnd b k
  cuts := cuts b k
  nat {_ _ _ _ _ _ p q f g h} e :=
    let w := (model b k).nat (e.relabel Vertex.node)
    ⟨((preservesOrder_map b k f).comp (preservesOrder_fst b k q)).ext
      ((preservesOrder_fst b k p).comp (arrowFrame_map b g)) w.1,
     ((preservesOrder_map b k f).comp (preservesOrder_snd b k q)).ext
      ((preservesOrder_snd b k p).comp (preservesOrder_map b k h)) w.2⟩
  coassoc p q r s :=
    let w := (model b k).coassoc (p.relabel _) (q.relabel _) (r.relabel _) (s.relabel _)
    ⟨((preservesOrder_fst b k p).comp (arrowFrame_fst b q)).ext
      (preservesOrder_fst b k r) w.1,
     ((preservesOrder_fst b k p).comp (arrowFrame_snd b q)).ext
      ((preservesOrder_snd b k r).comp (preservesOrder_fst b k s)) w.2.1,
     ((preservesOrder_snd b k r).comp (preservesOrder_snd b k s)).ext
      (preservesOrder_snd b k p) w.2.2⟩
  start x :=
    (preservesOrder_snd b k (.start x)).ext (PreservesOrder.id _) ((model b k).start _)

variable (b : Bool) (k : d.SideIndex b)

theorem moduleIndex_cast (i : x.Gap) :
    ((d.moduleIndex b k).obj x).color i.castSucc = ((d.algebraIndex b).obj x).color i :=
  moduleContext_cast b k i

theorem moduleIndex_top :
    ((d.moduleIndex b k).obj x).color x.top = moduleSlot b k x.finalColor :=
  moduleContext_top b k

theorem moduleIndex_fst (p : CutAt x l r) (i : l.Gap) :
    HasInputs ((d.moduleIndex b k).fst p) (orientGap b i) [gapSlot b (p.gapFst i)] :=
  hasInputs_fst b k p i

theorem moduleIndex_snd (p : CutAt x l r) (i : r.Gap) :
    HasInputs ((d.moduleIndex b k).snd p) (gapSlot b i) [gapSlot b (p.gapSnd i)] :=
  hasInputs_snd b k p i

theorem moduleIndex_snd_top (p : CutAt x l r) :
    HasInputs ((d.moduleIndex b k).snd p) r.top [x.top] :=
  hasInputs_snd_top b k p

theorem moduleIndex_snd_all (p : CutAt x l r) (i : r.Pos) :
    HasInputs ((d.moduleIndex b k).snd p) (orientSlot b i) [orientSlot b (p.snd i)] := by
  cases i using Fin.lastCases with
  | last =>
    erw [p.snd_top, orientSlot_last, orientSlot_last]
    exact moduleIndex_snd_top ..
  | cast i =>
    erw [orientSlot_cast, orientSlot_cast b (p.gapSnd i)]
    exact moduleIndex_snd ..

end SplitSeam

namespace VertexString
variable {V : Type} {x y : VertexString V} {loose : Bool}

/-- Interval of slots, including chamber slot at final output. -/
def ActiveMap.inputSlots (f : ActiveMap loose x y) (i : y.Pos) : List x.Pos :=
  Fin.lastCases
    ((steps (f y.top) x.top).map Fin.castSucc ++ [x.top])
    (fun j => (steps (f j.castSucc) (f j.succ)).map Fin.castSucc)
    i

theorem ActiveMap.inputSlots_cast (f : ActiveMap loose x y) (i : y.Gap) :
    f.inputSlots i.castSucc = (steps (f i.castSucc) (f i.succ)).map Fin.castSucc := by
  rw [ActiveMap.inputSlots, Fin.lastCases_castSucc]

theorem ActiveMap.inputSlots_top (f : ActiveMap loose x y) :
    f.inputSlots y.top = (steps (f y.top) x.top).map Fin.castSucc ++ [x.top] := by
  erw [ActiveMap.inputSlots, Fin.lastCases_last]

theorem ActiveMap.snoc_steps (f : ActiveMap loose x y) (v : V) (i : y.Pos) :
    steps (f.snoc v i.castSucc) (f.snoc v i.succ) = f.inputSlots i := by
  cases i using Fin.lastCases with
  | last => erw [f.snoc_cast,(f.snoc v).final,f.inputSlots_top,steps_castSucc_last]
  | cast i => erw [f.snoc_cast,f.snoc_cast v i.succ,steps_castSucc,f.inputSlots_cast]

end VertexString

namespace SplitSeam
open ModuleStrings InputOrder
variable {d : SplitSeam.{0}} (b : Bool) (k : d.SideIndex b) {x y : VertexString d.Node}

theorem moduleIndex_map (f : VertexString.ActiveMap true x y) (i : y.Pos) :
    HasInputs ((d.moduleIndex b k).map f) (orientSlot b i)
      ((flipList b (f.inputSlots i)).map (orientSlot b)) := by
  let t := (f.relabel Vertex.node).snoc (anchorVertex b k)
  have h := preservesOrder_map b k f i
  change HasInputs (moduleDiagramMap b k f) (orientSlot b i)
    ((flipList b
      (order (((PathColor.plus d.Vertex).map t).hom.term i))).map (orientSlot b)) at h
  erw [PathColor.plus_order, (f.relabel _).snoc_steps] at h
  exact h

end SplitSeam

end

end OAI.CategoryTheory.DG

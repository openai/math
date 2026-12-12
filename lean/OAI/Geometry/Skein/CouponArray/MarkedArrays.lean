import OAI.Geometry.Skein.CouponArray.ArrayMaps

/-!
An array map induces an operation at each output cell. Partial markings record the history of
selected input cells.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra PhasedTangle Function

variable {P Q : Topology.Prism}

namespace OperationOps
open EnhancedSewing

variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {I J K : Type} {b : I → Color T P} {c : Color T P}
    {d : J → Color T P} {e : K → Color T P}

theorem mapNames_agree [Finite I] (z : Operation b c) (n n' : ∀ i, ObjectFamily (b i))
    (k : ∀ i ∈ z.used, n i = n' i) :
    z.evaluate n = z.evaluate n' :=
  congrArg z.operationFamily.evaluate (funext fun i => k i i.property)

theorem part_eq [Finite I] (z : Operation b c)
    {w w' : ∀ i : z.used, Operation d (b i)} {s : DisjointUses w} {s' : DisjointUses w'}
    (k : ∀ i, w i = w' i) : z.part w s = z.part w' s' := by
  cases funext k
  rfl

theorem sub_eq [Finite I] (z : Operation b c)
    {w w' : ∀ i, Operation d (b i)} {s : DisjointUses w} {s' : DisjointUses w'}
    (k : ∀ i ∈ z.used, w i = w' i) :
    z.sub w s = z.sub w' s' :=
  part_eq z (fun i => k i i.property)

theorem disjointUses_sub [Finite J] {w : ∀ i, Operation d (b i)} (s : DisjointUses w)
    {v : ∀ j, Operation e (d j)} (t : DisjointUses v) :
    DisjointUses (fun i => (w i).sub v t) := by
  rintro i i' k ⟨⟨j, h⟩, hk⟩ ⟨⟨j', h'⟩, hk'⟩
  obtain rfl := t hk hk'
  exact s h h'

theorem sub_sub_eq [Finite I] [Finite J] (z : Operation b c)
    {w : ∀ i, Operation d (b i)} {s : DisjointUses w}
    {v : ∀ j, Operation e (d j)} {t : DisjointUses v}
    {w' : ∀ i, Operation e (b i)} {s' : DisjointUses w'}
    (k : ∀ i ∈ z.used, (w i).sub v t = w' i) :
    (z.sub w s).sub v t = z.sub w' s' :=
  (z.sub_sub w s v t (disjointUses_sub s t)).trans (sub_eq z k)

theorem sub_shift [Finite I] [Finite J] (r : I → J) (hr : Injective r)
    (z : Operation (fun i => d (r i)) c)
    (v : ∀ j, Operation e (d j)) (t : DisjointUses v) :
    (z.shift d r hr).sub v t = z.sub _ (t.pre hr) :=
  sub_sub_eq z (fun _ _ => Operation.var_sub ..)

theorem pull_shift [Finite I] (r : I → J) (hr : Injective r)
    (z : Operation (fun i => d (r i)) c) (p : Q ⟶ P) :
    (z.shift d r hr).pull p = (z.pull p).shift (fun j => (d j).pull p) r hr :=
  (z.pull_sub _ _ p).trans (sub_eq _ (fun _ _ => Operation.pull_var ..))

theorem null_sub [Finite I] (n : ObjectFamily c) (w : ∀ i, Operation d (b i)) (s : DisjointUses w) :
    (Operation.null b n).sub w s = Operation.null d n := by
  refine Operation.ext ?_ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_
  · simp [Operation.used_sub, Operation.null]
  · exact fun _ _ _ k => (show False from k).elim

theorem pull_null (n : ObjectFamily c) (p : Q ⟶ P) :
    (Operation.null b n).pull p = Operation.null (fun i => (b i).pull p) (n.pull p) := rfl

theorem disjointUses_null (n : ∀ i, ObjectFamily (b i)) :
    DisjointUses (fun i => Operation.null d (n i)) :=
  fun _ _ _ h _ => (show False from h).elim

theorem sub_null [Finite I] (z : Operation b c) (d : J → Color T P) (n : ∀ i, ObjectFamily (b i)) :
    z.sub (fun i => Operation.null d (n i)) (disjointUses_null n) = Operation.null d
      (z.evaluate n) := by
  refine Operation.ext ?_ ?_ (fun _ _ _ _ => rfl) ?_
  · simp [Operation.used_sub, Operation.null]
  · exact fun p _ _ _ => ((z.op p).underlying_insert (fun i => (n i).get p)).symm
  · exact fun _ _ _ k => (show False from k).elim

theorem null_mapNames [Finite I] (z : Operation b c) (h : z.used = ∅)
    (n : ∀ i, ObjectFamily (b i)) :
    Operation.null b (z.evaluate n) = z := by
  rw [← sub_null]
  refine Eq.trans (sub_eq z ?_) z.sub_var
  simp [h]

end OperationOps

variable {H : Decoration}

section select
variable {I J : Type} {b : I → Color (Rectangles H) P} {c : Color (Rectangles H) P}
    {d : J → Color (Rectangles H) P}

theorem used_select (i : I) (e : b i = c) :
    (selectOperation b i c e).used = {i} := by subst c; rfl

theorem shift_select [Finite I] (r : I → J) (hr : Injective r)
    (i : I) (e : d (r i) = c) :
    (selectOperation (fun i => d (r i)) i c e).shift d r hr = selectOperation d (r i) c e := by
  subst c
  exact Operation.var_sub ..

theorem decorationAt_select (i : I) (e : b i = c)
    {j} (h : j ∈ (selectOperation b i c e).used) :
    Decoration.decorationAt (selectOperation b i c e) h = 1 := by
  subst c; obtain rfl : j = i := h; rfl

theorem forgetDecoration_select (i : I) (e : b i = c) :
    (Decoration.forgetDecoration H).operation (selectOperation b i c e) =
      selectOperation _ i _ (congrArg (Decoration.forgetDecoration H).color e) := by
  subst c; exact (Decoration.forgetDecoration H).var ..

end select

variable {A B C : ArrayFamily}

abbrev LayoutFamily (P : Topology.Prism) (A : ArrayFamily) := ∀ i, Layout P (A.dim i)

namespace LayoutFamily

def pull (x : LayoutFamily P A) (r : Q ⟶ P) : LayoutFamily Q A := fun i => (x i).pull r

def color (x : LayoutFamily P A) (H : Decoration) (i : A.Cells) : Color (Rectangles H) P :=
  (x i.1).color H i.2

abbrev edgeColor (x : LayoutFamily P A) := x.color .plain

abbrev Cast (x : LayoutFamily P A) (H : Decoration) := ∀ i, ObjectFamily (x.color H i)

end LayoutFamily

namespace ArrayAction
variable (v : ArrayAction)

abbrev ActsOn (f : ArrayMap H P A B) (x : LayoutFamily P A) (y : LayoutFamily P B) :=
  v.layouts.mapArrays f x = y

variable {f : ArrayMap H P A B} {g : ArrayMap H P B C}
    {x : LayoutFamily P A} {y : LayoutFamily P B} {z : LayoutFamily P C}

variable {v} in
theorem ActsOn.id : v.ActsOn (.id H P A) x x :=
  v.layouts.mapArrays_id H x

variable {v} in
theorem ActsOn.pull (a : v.ActsOn f x y) (r : Q ⟶ P) :
    v.ActsOn (f.pull r) (x.pull r) (y.pull r) := by
  subst y; exact (v.layouts.pullArrays_mapArrays ..).symm

variable {v} in
theorem ActsOn.seq (a : v.ActsOn f x y) (b : v.ActsOn g y z) :
    v.ActsOn (f.seq g) x z := by
  subst z; subst y; exact (v.layouts.mapArrays_mapArrays ..).symm

variable {v} in
theorem ActsOn.atBar (a : v.ActsOn f x y) (j) :
    v.Acts (f.bar j) (x (f.src j)) (y j) :=
  congrFun a j

private theorem pinInj (A : ArrayFamily) (i : A.idx) :
    Injective (fun j => (⟨i, j⟩ : A.Cells)) := by
  intro j j' e; cases e; rfl

def undecoratedOp (a : v.ActsOn f x y) (j : B.Cells) : Operation x.edgeColor (y.edgeColor j) :=
  (v.induce (a.atBar j.1) j.2).shift x.edgeColor _ (pinInj A _)

theorem uses_line (a : v.ActsOn f x y) (j : B.Cells) (i) :
    i ∈ (v.undecoratedOp a j).used ↔ f.hit i j := by
  rw [undecoratedOp, Operation.used_shift, v.used]
  simp [ArrayMap.hit, eq_comm]

theorem line_pull (a : v.ActsOn f x y) (r : Q ⟶ P) (j) :
    v.undecoratedOp (a.pull r) j = (v.undecoratedOp a j).pull r := by
  rw [undecoratedOp, undecoratedOp, OperationOps.pull_shift]
  exact congrArg (Operation.shift _ _ _) (v.pull (a.atBar _) r j.2)

theorem line_seq (a : v.ActsOn f x y) (b : v.ActsOn g y z)
    (d : DisjointUses (v.undecoratedOp a)) (k : C.Cells) :
    v.undecoratedOp (a.seq b) k = (v.undecoratedOp b k).sub (v.undecoratedOp a) d := by
  unfold undecoratedOp
  rw [OperationOps.sub_shift]
  refine (congrArg (Operation.shift x.edgeColor _ (pinInj A _))
    (v.seq (a.atBar _) (b.atBar _) (v.disjointUses _) k.2)).trans ?_
  exact OperationOps.sub_sub_eq _ (fun _ _ => rfl)

theorem line_select (a : v.ActsOn f x y) (s : f.Select)
    {i j} (p : f.hit i j) :
    ∃ e : x.edgeColor i = y.edgeColor j, v.undecoratedOp a j = selectOperation _ _ _ e := by
  rcases p with ⟨i, h, rfl⟩
  obtain ⟨e, k⟩ := v.inert (a.atBar _) i j.2 (s _).1 h
  exact ⟨e, (congrArg (Operation.shift x.edgeColor _ (pinInj A _)) k).trans (shift_select ..)⟩

def cellOp (a : v.ActsOn f x y) (j : B.Cells) : Operation (x.color H) (y.color H j) :=
  Decoration.decorate ((Decoration.trivialDecoration H).operation (v.undecoratedOp a j))
    (fun i => f.decorationAt ((v.uses_line a j _).mp i.property))

theorem forgetDecoration_cellOp (a : v.ActsOn f x y) (j : B.Cells) :
    (Decoration.forgetDecoration H).operation (v.cellOp a j) = v.undecoratedOp a j := rfl

theorem uses_cellOp (a : v.ActsOn f x y) (j : B.Cells) (i) :
    i ∈ (v.cellOp a j).used ↔ f.hit i j := v.uses_line a j i

theorem decorationAt_cellOp (a : v.ActsOn f x y) {i j} (p : f.hit i j) :
    Decoration.decorationAt (v.cellOp a j) ((v.uses_cellOp ..).mpr p) = f.decorationAt p := rfl

theorem cellOp_disjointUses (a : v.ActsOn f x y) (h : f.Linear) : DisjointUses (v.cellOp a) := by
  intro _ _ _
  rw [uses_cellOp, uses_cellOp]
  exact fun p q => h p q

theorem cellOp_pull (a : v.ActsOn f x y) (r : Q ⟶ P) (j) :
    v.cellOp (a.pull r) j = (v.cellOp a j).pull r :=
  Decoration.ext (v.line_pull a r j) (fun _ _ _ => rfl)

theorem cellOp_seq (a : v.ActsOn f x y) (b : v.ActsOn g y z)
    (d : DisjointUses (v.cellOp a)) (k : C.Cells) :
    v.cellOp (a.seq b) k = (v.cellOp b k).sub (v.cellOp a) d := by
  apply Decoration.ext
  · rw [DecorationMap.sub]
    exact v.line_seq a b d k
  · rintro i _ ⟨⟨j, h⟩, p⟩
    rw [Decoration.decorationAt_sub _ _ _ h p]
    exact ArrayMap.decorationAt_seq ((v.uses_cellOp ..).mp p) ((v.uses_cellOp ..).mp h)

theorem cellOp_select (a : v.ActsOn f x y) (s : f.Select)
    {i j} (p : f.hit i j) :
    ∃ e : x.color H i = y.color H j, v.cellOp a j = selectOperation _ _ _ e := by
  obtain ⟨e, k⟩ := v.line_select a s p
  refine ⟨congrArg (Decoration.trivialDecoration H).color e, Decoration.ext ?_ ?_⟩
  · rw [forgetDecoration_select]
    exact k
  · intro i hi _
    rw [decorationAt_select]
    exact s.decorationAt ((v.uses_cellOp ..).mp hi)

theorem cellOp_id (x : LayoutFamily P A) (H : Decoration) (j : A.Cells) :
    v.cellOp (.id (x := x) (H := H)) j = Operation.var (x.color H) j :=
  let ⟨_, k⟩ := v.cellOp_select .id .id ((ArrayMap.id_hit j j).mpr rfl)
  k

theorem available_any (v : ArrayAction) (c : Color (Rectangles H) P) : Nonempty (ObjectFamily c) :=
  (v.available ((Decoration.forgetDecoration H).color c)).map
    (Decoration.forgetDecoration H).objectFamily.symm

def actOnLabels (a : v.ActsOn f x y) (n : x.Cast H) : y.Cast H :=
  fun j => (v.cellOp a j).evaluate n

theorem actOnLabels_agree (a : v.ActsOn f x y) (n n' : x.Cast H) (j)
    (h : ∀ i, f.hit i j → n i = n' i) :
    v.actOnLabels a n j = v.actOnLabels a n' j :=
  OperationOps.mapNames_agree _ _ _ (fun i hi => h i ((v.uses_cellOp ..).mp hi))

theorem actOnLabels_id (n : x.Cast H) : v.actOnLabels .id n = n := by
  funext j
  rw [actOnLabels, cellOp_id]; rfl

theorem actOnLabels_pull (a : v.ActsOn f x y) (n : x.Cast H) (r : Q ⟶ P) :
    v.actOnLabels (a.pull r) (fun i => (n i).pull r) =
      fun j => (v.actOnLabels a n j).pull r := by
  funext j; rw [actOnLabels, cellOp_pull _ a]; rfl

theorem actOnLabels_seq (a : v.ActsOn f x y) (b : v.ActsOn g y z)
    (h : f.Linear) (n : x.Cast H) :
    v.actOnLabels (a.seq b) n = v.actOnLabels b (v.actOnLabels a n) := by
  funext j; rw [actOnLabels, cellOp_seq _ a b (v.cellOp_disjointUses a h)]; rfl

end ArrayAction

end

end OAI.Geometry.Skein.CouponArray

/-! Deck is the category J of histories in the coupon argument. -/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra OAI.CategoryTheory.DG

structure MarkedArrays (_v : ArrayAction) (H : Decoration) where
  prism : Topology.Prism
  arrayFamily : ArrayFamily
  layoutFamily : LayoutFamily prism arrayFamily
  M : Set arrayFamily.Cells
  mark (i) : i ∈ M → ObjectFamily (layoutFamily.color H i)

namespace MarkedArrays

variable {v : ArrayAction} {H : Decoration} {P Q R : Topology.Prism}

abbrev Cells (x : MarkedArrays v H) := x.arrayFamily.Cells

abbrev color (x : MarkedArrays v H) := x.layoutFamily.color H

abbrev Cast (x : MarkedArrays v H) := x.layoutFamily.Cast H

def Fits (x : MarkedArrays v H) (n : x.Cast) := ∀ i (hi : i ∈ x.M), n i = x.mark i hi

open Classical in
def fill (x : MarkedArrays v H) : x.Cast :=
  fun i => if h : i ∈ x.M then x.mark i h else (v.available_any _).some

theorem fits (x : MarkedArrays v H) : x.Fits x.fill := by
  intro i hi; simp [fill, hi]

structure Hom (x y : MarkedArrays v H) where
  base : y.prism ⟶ x.prism
  arrayMap : ArrayMap H y.prism x.arrayFamily y.arrayFamily
  linear : arrayMap.Linear
  actsOn : v.ActsOn arrayMap (x.layoutFamily.pull base) y.layoutFamily
  locked : ∀ ⦃i j⦄, arrayMap.hit i j → j ∈ y.M → i ∈ x.M
  fits : ∀ ⦃n : x.Cast⦄, x.Fits n →
    y.Fits (v.actOnLabels actsOn (fun i => (n i).pull base))

variable {x y z : MarkedArrays v H}

namespace Hom

abbrev cellOp (f : Hom x y) (j) :
    Operation (fun i => (x.color i).pull f.base) (y.color j) :=
  v.cellOp f.actsOn j

abbrev actOnLabels (f : Hom x y) (n : x.Cast) : y.Cast :=
  v.actOnLabels f.actsOn (fun i => (n i).pull f.base)

theorem ext {f g : Hom x y} (b : f.base = g.base) (s : f.arrayMap = g.arrayMap) : f = g := by
  cases f; cases g; cases b; cases s; rfl

private theorem actOnLabels_act_pull (f : Hom x y) (n : x.Cast) (r : P ⟶ y.prism) :
    v.actOnLabels (f.actsOn.pull r) (fun i => (n i).pull (r ≫ f.base)) =
      fun j => (f.actOnLabels n j).pull r :=
  v.actOnLabels_pull f.actsOn (fun i => (n i).pull f.base) r

end Hom

instance : Category (MarkedArrays v H) where
  Hom := Hom
  id x := {
    base := 𝟙 _
    arrayMap := .id ..
    linear := .id
    actsOn := .id
    locked := by intro i j h; cases (ArrayMap.id_hit ..).mp h; exact id
    fits := by
      intro n h
      change x.Fits (v.actOnLabels .id n)
      rwa [v.actOnLabels_id] }
  comp f g := {
    base := g.base ≫ f.base
    arrayMap := (f.arrayMap.pull g.base).seq g.arrayMap
    linear := (f.linear.pull _).seq g.linear
    actsOn := (f.actsOn.pull _).seq g.actsOn
    locked := by
      intro i k p h
      obtain ⟨j, q, r⟩ := (ArrayMap.seq_hit ..).mp p
      exact f.locked q (g.locked r h)
    fits := by
      intro n h
      rw [v.actOnLabels_seq (f.actsOn.pull _) g.actsOn (f.linear.pull _), f.actOnLabels_act_pull]
      exact g.fits (f.fits h) }
  id_comp f := Hom.ext rfl f.arrayMap.id_seq
  comp_id f := Hom.ext rfl f.arrayMap.seq_id
  assoc f g h := by
    refine Hom.ext rfl ?_
    change (((f.arrayMap.pull g.base).seq g.arrayMap).pull h.base).seq h.arrayMap =
      (f.arrayMap.pull (h.base ≫ g.base)).seq ((g.arrayMap.pull h.base).seq h.arrayMap)
    rw [ArrayMap.seq_pull, ArrayMap.pull_pull, ArrayMap.assoc]

theorem base_comp (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).base = g.base ≫ f.base := rfl

namespace Hom

theorem hit_comp (f : x ⟶ y) (g : y ⟶ z) (i k) :
    (f ≫ g).arrayMap.hit i k ↔ ∃ j, f.arrayMap.hit i j ∧ g.arrayMap.hit j k :=
  ArrayMap.seq_hit ..

theorem disjointUses (f : x ⟶ y) : DisjointUses f.cellOp := v.cellOp_disjointUses _ f.linear

theorem used (f : x ⟶ y) (j i) : i ∈ (f.cellOp j).used ↔ f.arrayMap.hit i j :=
  v.uses_cellOp ..

theorem cellOp_id (x : MarkedArrays v H) (i) :
    (𝟙 x : x ⟶ x).cellOp i = Operation.var x.color i :=
  v.cellOp_id ..

theorem cellOp_comp (f : x ⟶ y) (g : y ⟶ z) (k) :
    (f ≫ g).cellOp k =
      (g.cellOp k).sub (fun j => (f.cellOp j).pull g.base) f.disjointUses := by
  refine (v.cellOp_seq (f.actsOn.pull g.base) g.actsOn
    (v.cellOp_disjointUses _ (f.linear.pull _)) k).trans ?_
  exact OperationOps.sub_eq _ (fun _ _ => v.cellOp_pull ..)

theorem actOnLabels_id (n : x.Cast) : (𝟙 x : x ⟶ x).actOnLabels n = n := v.actOnLabels_id n

theorem fits_actOnLabels (f : x ⟶ y) {n} (h : x.Fits n) : y.Fits (f.actOnLabels n) := f.fits h

theorem select (f : x ⟶ y) (s : f.arrayMap.Select) {i j} (p : f.arrayMap.hit i j) :
    ∃ e : (x.color i).pull f.base = y.color j,
      f.cellOp j = selectOperation (fun i => (x.color i).pull f.base) i _ e :=
  v.cellOp_select f.actsOn s p

def Keeps (f : x ⟶ y) :=
  ∀ j, (∀ i, f.arrayMap.hit i j → i ∈ x.M) → j ∈ y.M

theorem Keeps.comp {f : x ⟶ y} {g : y ⟶ z}
    (hf : f.Keeps) (hg : g.Keeps) : Keeps (f ≫ g) :=
  fun k h => hg k (fun j q => hf j (fun i p =>
    h i ((hit_comp ..).mpr ⟨_, p, q⟩)))

def lift (f : x ⟶ y) (keeps : f.Keeps) (g : x ⟶ z)
    (r : z.prism ⟶ y.prism) (w : ArrayMap H z.prism y.arrayFamily z.arrayFamily) (linear : w.Linear)
    (base : r ≫ f.base = g.base) (song : (f.arrayMap.pull r).seq w = g.arrayMap) :
    y ⟶ z := by
  have plays : v.ActsOn w (y.layoutFamily.pull r) z.layoutFamily := by
    rw [← (f.actsOn.pull r)]
    unfold ArrayAction.ActsOn
    rw [ArraySystem.mapArrays_mapArrays, song]
    change v.layouts.mapArrays g.arrayMap (x.layoutFamily.pull (r ≫ f.base)) = _
    rw [base]; exact g.actsOn
  have locked : ∀ ⦃j k⦄, w.hit j k → k ∈ z.M → j ∈ y.M := by
    intro j k q h
    apply keeps
    intro i p
    refine g.locked ?_ h
    rw [← song]
    exact (ArrayMap.seq_hit ..).mpr ⟨j, p, q⟩
  refine ⟨r, w, linear, plays, locked, ?_⟩
  intro n hn k hk
  have e : z.Fits (v.actOnLabels plays (fun j => (f.actOnLabels x.fill j).pull r)) := by
    rw [← f.actOnLabels_act_pull, ← v.actOnLabels_seq _ plays (f.linear.pull _)]
    rcases g with ⟨_, _, _, _, _, hg⟩
    cases base; cases song
    exact hg x.fits
  refine Eq.trans (v.actOnLabels_agree plays _ _ k ?_) (e k hk)
  intro j q
  change (n j).pull r = _
  rw [hn j (locked q hk), f.fits_actOnLabels x.fits j (locked q hk)]

end Hom

/-! ## Prism motion -/

def pull (x : MarkedArrays v H) (r : P ⟶ x.prism) : MarkedArrays v H :=
  ⟨P, x.arrayFamily, x.layoutFamily.pull r, x.M, fun i h => (x.mark i h).pull r⟩

def step (x : MarkedArrays v H) (r : P ⟶ x.prism) : x ⟶ x.pull r where
  base := r
  arrayMap := .id ..
  linear := .id
  actsOn := .id
  locked := by intro i j h; cases (ArrayMap.id_hit ..).mp h; exact id
  fits := by
    intro n hn
    rw [v.actOnLabels_id]
    exact fun i hi => congrArg (·.pull r) (hn i hi)

theorem keeps_step (x : MarkedArrays v H) (r : P ⟶ x.prism) : (x.step r).Keeps :=
  fun i h => h i ((ArrayMap.id_hit ..).mpr rfl)

def push (x : MarkedArrays v H) {B : ArrayFamily} (f : ArrayMap H x.prism x.arrayFamily B) :
    MarkedArrays v H where
  prism := x.prism
  arrayFamily := B
  layoutFamily := v.layouts.mapArrays f x.layoutFamily
  M := { j | ∀ i, f.hit i j → i ∈ x.M }
  mark j _ := v.actOnLabels (f := f) rfl x.fill j

def send (x : MarkedArrays v H) {B : ArrayFamily} (f : ArrayMap H x.prism x.arrayFamily B)
    (h : f.Linear) :
    x ⟶ x.push f where
  base := 𝟙 _
  arrayMap := f
  linear := h
  actsOn := rfl
  locked := fun _ _ p hj => hj _ p
  fits := by
    intro n hn j hj
    refine v.actOnLabels_agree (f := f) rfl n x.fill j (fun i p => ?_)
    rw [hn i (hj i p), x.fits i (hj i p)]

theorem keeps_send (x : MarkedArrays v H) {B : ArrayFamily} (f : ArrayMap H x.prism x.arrayFamily B)
    (h : f.Linear) : (x.send f h).Keeps :=
  fun _ h => h

abbrev cell (x : MarkedArrays v H) (i : x.Cells) : MarkedArrays v H := x.push (.cell H x.prism i)

abbrev pick (x : MarkedArrays v H) (i : x.Cells) : x ⟶ x.cell i :=
  x.send _ (ArrayMap.linear_cell i)

theorem cell_M (x : MarkedArrays v H) (i : x.Cells) (j) : j ∈ (x.cell i).M ↔ i ∈ x.M := by
  change (∀ k, (ArrayMap.cell H x.prism i).hit k j → k ∈ x.M) ↔ _
  simp [ArrayMap.cell_hit]

def bare (v : ArrayAction) (H : Decoration) (P : Topology.Prism) (A : ArrayFamily)
    (x : LayoutFamily P A) :
    MarkedArrays v H :=
  ⟨P, A, x,∅, fun _ h => (show False from h).elim⟩

def toBare (x : MarkedArrays v H) {A : ArrayFamily} (r : P ⟶ x.prism)
    (f : ArrayMap H P x.arrayFamily A)
    (h : f.Linear) {z : LayoutFamily P A} (e : v.ActsOn f (x.layoutFamily.pull r) z) :
    x ⟶ bare v H P A z :=
  ⟨r, f, h, e, fun _ _ _ hy => (show False from hy).elim,
    fun _ _ _ hy => (show False from hy).elim⟩

def prismFunctor (v : ArrayAction) (H : Decoration) : MarkedArrays v H ⥤ Topology.Prismᵒᵖ where
  obj x := .op x.prism
  map f := f.base.op
  map_id _ := rfl
  map_comp _ _ := rfl

def empty (v : ArrayAction) (H : Decoration) (P : Topology.Prism) : MarkedArrays v H :=
  bare v H P .empty (fun i => Fin.elim0 i)

def toEmpty (x : MarkedArrays v H) (r : P ⟶ x.prism) : x ⟶ empty v H P :=
  x.toBare (A := .empty) r ⟨fun i => Fin.elim0 i⟩ (fun _ y => Fin.elim0 y.1)
    (funext fun i => Fin.elim0 i)

theorem empty_ext (f g : x ⟶ empty v H P) (e : f.base = g.base) : f = g :=
  Hom.ext e (ArrayMap.ext (fun i => Fin.elim0 i))

def emptyFunctor (v : ArrayAction) (H : Decoration) : Topology.Prismᵒᵖ ⥤ MarkedArrays v H where
  obj P := empty v H P.unop
  map r := toEmpty _ r.unop
  map_id _ := empty_ext _ _ rfl
  map_comp _ _ := empty_ext _ _ rfl

def prismFunctorAdj (v : ArrayAction) (H : Decoration) : prismFunctor v H ⊣ emptyFunctor v H where
  unit := { app := fun x => x.toEmpty (𝟙 _)
            naturality := fun _ _ _ => empty_ext _ _ rfl }
  counit := 𝟙 (𝟭 _)
  left_triangle_components _ := rfl
  right_triangle_components _ := empty_ext _ _ rfl

def cellIndex (v : ArrayAction) (H : Decoration) : MarkedSlots (MarkedArrays v H) where
  Cell := Cells
  hit f := f.arrayMap.hit
  unique := fun {_ _ f _ _ _} p => f.linear p
  hit_id := ArrayMap.id_hit
  hit_comp := Hom.hit_comp
  mark := M
  marked_preimage := fun {_ _ f _ _} p => f.locked p

end MarkedArrays

abbrev MarkedContext (v : ArrayAction) (H : Decoration) := SlotSubset (MarkedArrays.cellIndex v H)

namespace MarkedArrays

def W (v : ArrayAction) (H : Decoration) : MorphismProperty (ActiveCat (MarkedContext v H)) :=
  fun x y f => f.underlying.base.arrayMap.Select ∧
    (cellIndex v H).preimage f.underlying.base y.underlying.subset = x.underlying.subset

variable {v : ArrayAction} {H : Decoration}

instance : (W v H).IsMultiplicative where
  id_mem _ := ⟨.id, MarkedSlots.preimage_id ..⟩
  comp_mem := by
    intro x y z f g hf hg
    exact ⟨(hf.1.pull _).seq hg.1,
      show (cellIndex v H).preimage (f.underlying.base ≫ g.underlying.base) _ = _ by
        rw [MarkedSlots.preimage_comp, hg.2, hf.2]⟩

end MarkedArrays

end

end OAI.Geometry.Skein.CouponArray

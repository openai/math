module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Stack
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSelect
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Link

/-!
# Finite sums of ultraproduct links
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}
variable {J : Type*} [Finite J] {l : J → F.UPLink} {s : ∀ i, (C i).Stack J} {t : D.Stack J}

/-- Links relate the stacks. -/
structure Stacked (l : J → F.UPLink) (s : ∀ i, (C i).Stack J)
    (t : D.Stack J) (m : F.UPLink) : Prop where
  part_src (j) : ∀ᶠ i in (U : Filter _), (l j).src i = (s i).part j
  part_tgt (j) : (l j).tgt = t.part j
  src : ∀ᶠ i in (U : Filter _), m.src i = (s i).total
  tgt : m.tgt = t.total
  inc (j) : (l j).Arr m (fun i => (s i).inc j) (t.inc j)

namespace Stacked
variable (h : Stacked l s t m)
include h

theorem fits : FitsStack U s := m.fits.congr h.src

theorem up :
    LinkedStack (upStack h.fits) t (fun j => (l j).toLink) m.toLink where
  part_src j := ob_congr (h.part_src j)
  part_tgt := h.part_tgt
  src := ob_congr h.src
  tgt := h.tgt
  arr_inc j := (h.inc j).transport

theorem pr (j : J) : m.Arr (l j) (fun i => (s i).pr j) (t.pr j) := by
  refine arr_of _ _ ?_ (h.up.arr_pr j)
  filter_upwards [h.src,h.part_src j] with i hi ei
  rw [hi,ei]
  exact Stack.pr_on ..

theorem unique (k : Stacked l s t n) (e : m.src = n.src) :
    m = n :=
  ext_link e (h.up.unique k.up)

end Stacked

section
variable (l s t)
variable (hs : ∀ j, ∀ᶠ i in (U : Filter _), (l j).src i = (s i).part j)
variable (ht : ∀ j, (l j).tgt = t.part j)

include hs ht in
theorem exists_stack :
    ∃ m : F.UPLink, m.src = (fun i => (s i).total) ∧ m.tgt = t.total ∧ Stacked l s t m := by
  have fits : FitsStack U s := .of_part fun j => (l j).fits.congr (hs j)
  have linked := (upStack fits).linkedStack_linkOf t (fun j => (l j).toLink)
    (fun j => ob_congr (hs j)) ht
  refine ⟨ofLink _ fits.total linked.src.symm, rfl, linked.tgt, hs, ht,
    .of_forall fun _ => rfl, linked.tgt, fun j => arr_of _ _ ?_ ?_⟩
  · exact (hs j).mono fun i hi => by rw [hi]; exact Stack.inc_on ..
  · rw [toLink_ofLink]
    exact linked.arr_inc j

def stack : F.UPLink := select (exists_stack l s t hs ht)

@[simp, wt] theorem src_stack :
    (stack l s t hs ht).src = fun i => (s i).total := rfl

@[simp, wt] theorem tgt_stack :
    (stack l s t hs ht).tgt = t.total := rfl

theorem stacked_stack : Stacked l s t (stack l s t hs ht) :=
  select_spec (exists_stack l s t hs ht)

end

/-- Sum of links, for canonical sums. -/
def sum (l : J → F.UPLink) : F.UPLink :=
  stack l (fun i => Sheet.stack (fun j => (l j).src i))
    (Sheet.stack (fun j => (l j).tgt)) (fun _ => .of_forall fun _ => rfl) (fun _ => rfl)

@[simp, wt] theorem src_sum (l : J → F.UPLink) :
    (sum l).src = fun i => (Sheet.stack (fun j => (l j).src i)).total := rfl

@[simp, wt] theorem tgt_sum (l : J → F.UPLink) :
    (sum l).tgt = (Sheet.stack (fun j => (l j).tgt)).total := rfl

theorem stacked_sum (l : J → F.UPLink) :
    Stacked l (fun i => Sheet.stack (fun j => (l j).src i))
      (Sheet.stack (fun j => (l j).tgt)) (sum l) :=
  stacked_stack ..

@[simp] theorem toLink_sum (l : J → F.UPLink) :
    (sum l).toLink = Link.sum (fun j => (l j).toLink) := by
  have h := (stacked_sum l).up
  rw [upStack_stack _ (fun j => (l j).fits)] at h
  exact h.unique (Link.linkedStack_sum (fun j => (l j).toLink))

variable {r : ∀ i, J → (C i).Arr} {d : J → D.Arr}
variable {x y : D.Ob}

omit [Finite J] in
theorem Arr.sum {u : Finset J}
    (h : ∀ j ∈ u, m.Arr n (fun i => r i j) (d j)) :
    m.Arr n (fun i => (m.src i).sum (n.src i) u (r i)) (m.tgt.sum n.tgt u d) := by
  refine arr_of _ _ (.of_forall fun _ => ⟨rfl,rfl⟩) ?_
  rw [UP.arr_sum m.fits n.fits (fun j hj => (h j hj).host),
    Link.arr_sum _ _ (src_toLink _) (src_toLink _) (fun j hj => (h j hj).up_on)]
  exact Ob.sum_congr _ _ (fun j hj => (h j hj).transport)

theorem Arr.sumAll (h : ∀ j, m.Arr n (fun i => r i j) (d j)) :
    m.Arr n (fun i => (m.src i).sumAll (n.src i) (r i)) (m.tgt.sumAll n.tgt d) := by
  let := Fintype.ofFinite J
  simp only [Ob.sumAll_eq]
  exact Arr.sum fun j _ => h j

theorem Arr.sumAll_of (s : ∀ᶠ i in (U : Filter _), m.src i = X i) (t : m.tgt = x)
    (s' : ∀ᶠ i in (U : Filter _), n.src i = Y i) (t' : n.tgt = y)
    (h : ∀ j, m.Arr n (fun i => r i j) (d j)) :
    m.Arr n (fun i => (X i).sumAll (Y i) (r i)) (x.sumAll y d) := by
  subst x y
  exact (Arr.sumAll h).congr ((s.and s').mono fun _ e => by rw [e.1,e.2])

namespace Stacked
variable (hs : Stacked l s t m)
include hs

theorem lift_of (src : ∀ᶠ i in (U : Filter _), n.src i = X i) (tgt : n.tgt = x)
    (h : ∀ j, n.Arr (l j) (fun i => r i j) (d j)) :
    n.Arr m (fun i => (s i).lift (X i) (r i)) (t.lift x d) :=
  Arr.sumAll_of src tgt hs.src hs.tgt fun j => (hs.inc j).comp (h j)

theorem lift (h : ∀ j, n.Arr (l j) (fun i => r i j) (d j)) :
    n.Arr m (fun i => (s i).lift (n.src i) (r i)) (t.lift n.tgt d) :=
  hs.lift_of (.of_forall fun _ => rfl) rfl h

theorem desc_of (src : ∀ᶠ i in (U : Filter _), n.src i = X i) (tgt : n.tgt = x)
    (h : ∀ j, (l j).Arr n (fun i => r i j) (d j)) :
    m.Arr n (fun i => (s i).desc (X i) (r i)) (t.desc x d) :=
  Arr.sumAll_of hs.src hs.tgt src tgt fun j => (h j).comp (hs.pr j)

theorem desc (h : ∀ j, (l j).Arr n (fun i => r i j) (d j)) :
    m.Arr n (fun i => (s i).desc (n.src i) (r i)) (t.desc n.tgt d) :=
  hs.desc_of (.of_forall fun _ => rfl) rfl h

theorem diag {l' : J → F.UPLink} {s' : ∀ i, (C i).Stack J} {t' : D.Stack J}
    (hs' : Stacked l' s' t' n)
    (h : ∀ j, (l j).Arr (l' j) (fun i => r i j) (d j)) :
    m.Arr n (fun i => (s i).diag (s' i) (r i)) (t.diag t' d) :=
  Arr.sumAll_of hs.src hs.tgt hs'.src hs'.tgt fun j =>
    (hs'.inc j).comp ((h j).comp (hs.pr j))

theorem mat {K : Type*} [Finite K]
    {l' : K → F.UPLink} {s' : ∀ i, (C i).Stack K} {t' : D.Stack K}
    {P : ∀ i, K → J → (C i).Arr} {Q : K → J → D.Arr}
    (hs' : Stacked l' s' t' n)
    (h : ∀ k j, (l j).Arr (l' k) (fun i => P i k j) (Q k j)) :
    m.Arr n (fun i => (s i).mat (s' i) (P i)) (t.mat t' Q) :=
  hs'.lift_of hs.src hs.tgt fun k =>
    hs.desc_of (hs'.part_src k) (hs'.part_tgt k) (h k)

end Stacked

variable [F.PP] {W : ∀ i, J → (C i).Cut} {V : J → D.Cut}

omit [Finite J] in
theorem cut_finset_sup (m : F.UPLink) (u : Finset J) (W : ∀ i, J → (C i).Cut) :
    m.cut (fun i => u.sup (W i)) = u.sup (fun j => m.cut (fun i => W i j)) := by
  classical
  induction u using Finset.induction_on <;> simp [cut_sup, *]

omit [Finite J] in
theorem Cut.finset_sup {z : Finset J} (h : ∀ j ∈ z, m.Cut (fun i => W i j) (V j)) :
    m.Cut (fun i => z.sup (W i)) (z.sup V) := by
  classical
  induction z using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using Cut.bot m
  | @insert j z _ ih =>
    simp only [Finset.sup_insert]
    exact (h j (Finset.mem_insert_self ..)).sup (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem Stacked.cut_box (hs : Stacked l s t m) (W : ∀ i, J → (C i).Cut) :
    m.cut (fun i => (s i).box (W i)) = t.box (fun j => (l j).cut (fun i => W i j)) := by
  let := Fintype.ofFinite J
  simp only [Stack.box_eq, cut_finset_sup]
  exact Finset.sup_congr rfl fun j _ => (hs.inc j).cut_map _

theorem Stacked.box (hs : Stacked l s t m) (h : ∀ j, (l j).Cut (fun i => W i j) (V j)) :
    m.Cut (fun i => (s i).box (W i)) (t.box V) := by
  let := Fintype.ofFinite J
  simp only [Stack.box_eq]
  exact Cut.finset_sup fun j _ => (hs.inc j).map (h j)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

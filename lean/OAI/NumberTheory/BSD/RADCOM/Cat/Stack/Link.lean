module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Map

/-! Links between finite direct sums.

`LinkedStack` says that the links intertwine two sums. This relation
characterizes the total link in terms of the links on parts; that
canonical link is called `s.link t p`. For canonical sums, see
`Link.sum`. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


variable {D : Sheet} {F : C.Map D}

namespace Map

namespace Link
variable {X Y : C.Ob}

theorem arr_sum (l m : F.Link) (x : l.src = X) (y : m.src = Y)
    {s : Finset ι} {f : ι → C.Arr} (hf : ∀ i ∈ s, f i :ₒ X ⟶ Y) :
    l.arr m (X.sum Y s f) = l.tgt.sum m.tgt s (fun i => l.arr m (f i)) := by
  subst X Y
  unfold Link.arr
  rw [F.arr_sum l.dom m.dom hf,
    Ob.sum_comp _ (show l.iso.inv :ₒ l.tgt ⟶ F.ob l.src from by simp),
    Ob.comp_sum _ m.iso_on]

theorem arr_sumAll [Finite ι] (l m : F.Link) (x : l.src = X) (y : m.src = Y)
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ X ⟶ Y) :
    l.arr m (X.sumAll Y f) = l.tgt.sumAll m.tgt (fun i => l.arr m (f i)) := by
  let := Fintype.ofFinite ι
  rw [Ob.sumAll_eq, Ob.sumAll_eq]
  exact l.arr_sum m x y fun i _ => hf i

end Link

variable [Finite ι] [Finite κ]

/-- The links on parts and on totals relate two stacks. -/
structure LinkedStack (s : C.Stack ι) (t : D.Stack ι) (p : ι → F.Link) (w : F.Link) : Prop where
  part_src (i) : (p i).src = s.part i
  part_tgt (i) : (p i).tgt = t.part i
  src : w.src = s.total
  tgt : w.tgt = t.total
  arr_inc (i) : (p i).arr w (s.inc i) = t.inc i

namespace LinkedStack
variable {s s' : C.Stack ι} {t t' : D.Stack ι} {p p' : ι → F.Link}
  {w w' : F.Link} (h : LinkedStack s t p w) {X : C.Ob}
include h

theorem reindex (e : κ ≃ ι) :
    LinkedStack (s.reindex e) (t.reindex e) (fun i => p (e i)) w :=
  ⟨fun i => h.part_src (e i), fun i => h.part_tgt (e i), h.src, h.tgt, fun i => h.arr_inc (e i)⟩

theorem inc_on (i) : s.inc i :ₒ (p i).src ⟶ w.src := by simp [h.part_src,h.src]
theorem pr_on (i) : s.pr i :ₒ w.src ⟶ (p i).src := by simp [h.part_src,h.src]

theorem arr_pr (i) : w.arr (p i) (s.pr i) = t.pr i := by
  refine t.inc_ext ?_ (t.pr_on i) (fun j => ?_)
  · simp [h.tgt,h.part_tgt]
  conv_lhs => rw [← h.arr_inc, ← Link.arr_comp _ _ _ (h.inc_on j) (h.pr_on i)]
  by_cases e : i = j
  · subst j
    rw [s.pr_inc, t.pr_inc, ← h.part_src, Link.arr_id, h.part_tgt]
  · rw [s.pr_inc_ne e, t.pr_inc_ne e, ← h.part_src, ← h.part_src, Link.arr_zero,
      h.part_tgt, h.part_tgt]

theorem cut_box [F.PP] (U : ι → C.Cut) :
    w.cut (s.box U) = t.box (fun i => (p i).cut (U i)) := by
  let := Fintype.ofFinite ι
  rw [Stack.box_eq, Stack.box_eq, Link.cut_finset_sup]
  refine Finset.sup_congr rfl (fun i _ => ?_)
  rw [Link.cut_map _ _ _ (h.inc_on i), h.arr_inc]

theorem arr_lift (l : F.Link) (x : l.src = X)
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ X ⟶ s.part i) :
    l.arr w (s.lift X f) = t.lift l.tgt (fun i => l.arr (p i) (f i)) := by
  unfold Stack.lift
  rw [Link.arr_sumAll _ _ x h.src, h.tgt]
  · apply Ob.sumAll_congr
    intro i
    have u : f i :ₒ l.src ⟶ (p i).src := by rw [x, h.part_src]; exact hf i
    rw [Link.arr_comp _ _ _ u (h.inc_on i), h.arr_inc]
  · exact fun i => ⟨(hf i).src, s.tgt_inc i⟩

theorem arr_desc (l : F.Link) (x : l.src = X)
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ s.part i ⟶ X) :
    w.arr l (s.desc X f) = t.desc l.tgt (fun i => (p i).arr l (f i)) := by
  unfold Stack.desc
  rw [Link.arr_sumAll _ _ h.src x, h.tgt]
  · apply Ob.sumAll_congr
    intro i
    have u : f i :ₒ (p i).src ⟶ l.src := by rw [x, h.part_src]; exact hf i
    rw [Link.arr_comp _ _ _ (h.pr_on i) u, h.arr_pr]
  · exact fun i => ⟨s.src_pr i, (hf i).tgt⟩

theorem arr_diag (k : LinkedStack s' t' p' w')
    {f : ι → C.Arr} (hf : ∀ i, f i :ₒ s.part i ⟶ s'.part i) :
    w.arr w' (s.diag s' f) = t.diag t' (fun i => (p i).arr (p' i) (f i)) := by
  unfold Stack.diag
  rw [Link.arr_sumAll _ _ h.src k.src, h.tgt, k.tgt]
  · apply Ob.sumAll_congr
    intro i
    have u : f i :ₒ (p i).src ⟶ (p' i).src := by rw [h.part_src, k.part_src]; exact hf i
    rw [Link.arr_comp _ _ _ (u.comp (h.pr_on i)) (k.inc_on i),
      Link.arr_comp _ _ _ (h.pr_on i) u, h.arr_pr, k.arr_inc]
  · simp

theorem arr_mat {v : C.Stack κ} {v' : D.Stack κ} {q : κ → F.Link} (k : LinkedStack v v' q w')
    {f : κ → ι → C.Arr} (hf : ∀ j i, f j i :ₒ s.part i ⟶ v.part j) :
    w.arr w' (s.mat v f) = t.mat v' (fun j i => (p i).arr (q j) (f j i)) := by
  unfold Stack.mat
  rw [k.arr_lift w h.src, h.tgt]
  · refine congrArg (v'.lift _) (funext fun j => ?_)
    rw [h.arr_desc (q j) (k.part_src j) (hf j), k.part_tgt]
  · simp

/-- Comparison when sources have same parts (but realizations differ). -/
theorem arr_compare (k : LinkedStack s' t' p' w') (e : s.part = s'.part) :
    w.arr w' (s.compare s') = t.diag t' (fun i => (p i).cmp (p' i)) := by
  rw [Stack.compare, h.arr_diag k]
  · exact congrArg (t.diag t') (funext fun i => Link.arr_id_cmp _ _ (h.part_src i).symm)
  · simp [e]

theorem cmp (k : LinkedStack s t' p' w') :
    w.cmp w' = t.diag t' (fun i => (p i).cmp (p' i)) := by
  rw [← h.arr_compare k rfl, Stack.compare_self, Link.arr_id_cmp _ _ h.src.symm]

theorem unique (k : LinkedStack s t p w') : w = w' := by
  refine Link.eq_of_cmp (by rw [h.src, k.src]) ?_
  simp [h.cmp k, h.tgt, h.part_tgt, Stack.diag_id]

theorem part_unique (k : LinkedStack s t p' w) : p = p' := by
  funext i
  apply Link.ext_mono (by rw [h.part_src, k.part_src]) ((h.arr_inc i).trans (k.arr_inc i).symm)
  rw [k.arr_inc]
  exact t.mono_inc i

end LinkedStack

theorem linkedStack_send (F : C.Map D) (s : C.Stack ι) (d : ∀ i, F.Dom (s.part i)) :
    LinkedStack s (s.send F d) (fun i => F.link (s.part i)) (F.link s.total) where
  part_src i := F.src_link (d i)
  part_tgt i := F.tgt_link (d i)
  src := F.src_link (F.dom_total s d)
  tgt := F.tgt_link (F.dom_total s d)
  arr_inc i := F.link_arr (s.inc_on i) (d i) (F.dom_total s d)

theorem LinkedStack.of_pr {s : C.Stack ι} {t : D.Stack ι} {p : ι → F.Link} {w : F.Link}
    (ps : ∀ i, (p i).src = s.part i) (pt : ∀ i, (p i).tgt = t.part i)
    (ws : w.src = s.total) (wt' : w.tgt = t.total)
    (h : ∀ i, w.arr (p i) (s.pr i) = t.pr i) :
    LinkedStack s t p w := by
  refine ⟨ps, pt, ws, wt', fun i => t.pr_ext ?_ (t.inc_on i) (fun j => ?_)⟩
  · simp [pt,wt']
  · have hi : s.inc i :ₒ (p i).src ⟶ w.src := by simp [ps,ws]
    have hj : s.pr j :ₒ w.src ⟶ (p j).src := by simp [ps,ws]
    conv_lhs => rw [← h, ← Link.arr_comp _ _ _ hi hj]
    by_cases e : j = i
    · subst j
      rw [s.pr_inc, t.pr_inc, ← ps, Link.arr_id, pt]
    · rw [s.pr_inc_ne e, t.pr_inc_ne e, ← ps, ← ps, Link.arr_zero, pt, pt]

end Map

variable [Finite ι]

namespace Stack

variable (s : C.Stack ι) (t : D.Stack ι) (p : ι → F.Link)

theorem linkDom (a : ∀ i, (p i).src = s.part i) (i) : F.Dom (s.part i) :=
  (a i) ▸ (p i).dom

theorem linkOn (a : ∀ i, (p i).src = s.part i) (b : ∀ i, (p i).tgt = t.part i)
    (i) : (p i).iso :ₒ F.ob (s.part i) ⟶ t.part i := by simp [a,b]

section
/-- The unique link relating the stacks. -/
def linkOf (a : ∀ i, (p i).src = s.part i) (b : ∀ i, (p i).tgt = t.part i) :
    F.Link where
  src := s.total
  tgt := t.total
  dom := F.dom_total s (linkDom s p a)
  iso := (s.send F (linkDom s p a)).diag t fun i => (p i).iso
  iso_on := diag_on ..
  isIso := iso_diag _ _ (linkOn s t p a b) (fun i => (p i).isIso)

variable (a : ∀ i, (p i).src = s.part i) (b : ∀ i, (p i).tgt = t.part i)

@[simp, wt] theorem src_linkOf : (s.linkOf t p a b).src = s.total := rfl
@[simp, wt] theorem tgt_linkOf : (s.linkOf t p a b).tgt = t.total := rfl

theorem linkedStack_linkOf : Map.LinkedStack s t p (s.linkOf t p a b) := by
  refine ⟨a, b, rfl, rfl, fun i => Map.Link.arr_eq _ _ (by simp [a]) (by simp [b]) ?_⟩
  exact ((s.send F (linkDom s p a)).diag_inc t
    (f := fun i => (p i).iso) (linkOn s t p a b) i).symm

end

/-- Like `linkOf`, without proof arguments. -/
def link : F.Link :=
  if h : (∀ i, (p i).src = s.part i) ∧ (∀ i, (p i).tgt = t.part i) then
    s.linkOf t p h.1 h.2 else 0

variable (a : ∀ i, (p i).src = s.part i) (b : ∀ i, (p i).tgt = t.part i)
include a b

theorem link_eq : s.link t p = s.linkOf t p a b :=
  dite_eq_left ⟨a,b⟩

theorem linkedStack : Map.LinkedStack s t p (s.link t p) := by
  rw [s.link_eq t p a b]; exact s.linkedStack_linkOf t p a b

@[wt] theorem src_link : (s.link t p).src = s.total :=
  (s.linkedStack t p a b).src

@[wt] theorem tgt_link : (s.link t p).tgt = t.total :=
  (s.linkedStack t p a b).tgt

end Stack

namespace Map
namespace LinkedStack
variable {s : C.Stack ι} {t : D.Stack ι} {p : ι → F.Link} {w : F.Link}
  (h : LinkedStack s t p w)
include h

theorem eq_link : w = s.link t p :=
  h.unique (s.linkedStack t p h.part_src h.part_tgt)

theorem dom (i) : F.Dom (s.part i) :=
  (h.part_src i) ▸ (p i).dom

theorem iso_eq :
    w.iso = (s.send F h.dom).diag t (fun i => (p i).iso) :=
  congrArg Link.iso (h.unique (s.linkedStack_linkOf t p h.part_src h.part_tgt))

end LinkedStack

namespace Link
variable (p : ι → F.Link)

/-- Sum of a finite family of links. -/
def sum : F.Link :=
  (stack fun i => (p i).src).linkOf (stack fun i => (p i).tgt)
    p (fun _ => rfl) (fun _ => rfl)

@[simp, wt] theorem src_sum : (sum p).src = (stack fun i => (p i).src).total := rfl
@[simp, wt] theorem tgt_sum : (sum p).tgt = (stack fun i => (p i).tgt).total := rfl

theorem linkedStack_sum :
    LinkedStack (stack fun i => (p i).src) (stack fun i => (p i).tgt) p (sum p) :=
  Stack.linkedStack_linkOf ..

theorem linkedStack_sum_of {X : ι → C.Ob} {Y : ι → D.Ob}
    (a : ∀ i, (p i).src = X i) (b : ∀ i, (p i).tgt = Y i) :
    LinkedStack (stack X) (stack Y) p (sum p) := by
  rw [← funext a, ← funext b]
  exact linkedStack_sum p

@[simp] theorem arr_stack_inc (i) :
    (p i).arr (sum p) ((stack fun j => (p j).src).inc i) =
      (stack fun j => (p j).tgt).inc i :=
  (linkedStack_sum p).arr_inc i

@[simp] theorem arr_stack_pr (i) :
    (sum p).arr (p i) ((stack fun j => (p j).src).pr i) =
      (stack fun j => (p j).tgt).pr i :=
  (linkedStack_sum p).arr_pr i

theorem cut_stack_box [F.PP] {X : ι → C.Ob}
    (a : ∀ i, (p i).src = X i) (U : ι → C.Cut) :
    (sum p).cut ((stack X).box U) =
      (stack fun i => (p i).tgt).box (fun i => (p i).cut (U i)) :=
  (linkedStack_sum_of p a (fun _ => rfl)).cut_box U

end Link

theorem link_stack (F : C.Map D) [F.StrictAdd]
    (X : ι → C.Ob) (d : ∀ i, F.Dom (X i)) :
    F.link (stack X).total = Link.sum (fun i => F.link (X i)) := by
  have h := F.linkedStack_send (stack X) d
  rw [F.send_stack] at h
  exact h.unique (Link.linkedStack_sum_of _
    (fun i => F.src_link (d i)) (fun i => F.tgt_link (d i)))

end Map

namespace Stack
open Map
variable (s : C.Stack ι) (p : ι → F.Link) (w : F.Link)

/-- Produces the stack on given target objects. -/
def sendLink (a : ∀ i, (p i).src = s.part i) (b : w.src = s.total) : D.Stack ι where
  part i := (p i).tgt
  total := w.tgt
  inc i := (p i).arr w (s.inc i)
  pr i := w.arr (p i) (s.pr i)
  inc_on _ := Link.arr_on ..
  pr_on _ := Link.arr_on ..
  pr_inc i := by
    rw [← Link.arr_comp, s.pr_inc, ← a, Link.arr_id] <;> simp [a,b]
  pr_inc_ne h := by
    rw [← Link.arr_comp, s.pr_inc_ne h, ← a, ← a, Link.arr_zero] <;> simp [a,b]
  sum_inc_pr := by
    rw [← w.arr_id, b, ← s.sum_inc_pr, Link.arr_sumAll _ _ b b]
    · apply Ob.sumAll_congr
      intro i
      rw [← Link.arr_comp] <;> simp [a,b]
    · simp

variable (a : ∀ i, (p i).src = s.part i) (b : w.src = s.total)

@[simp, wt] theorem sendLink_total : (s.sendLink p w a b).total = w.tgt := rfl
@[simp, wt] theorem sendLink_part : (s.sendLink p w a b).part = fun i => (p i).tgt := rfl
@[wt] theorem sendLink_part_apply (i) : (s.sendLink p w a b).part i = (p i).tgt := rfl

@[simp] theorem sendLink_inc (i) :
    (s.sendLink p w a b).inc i = (p i).arr w (s.inc i) := rfl
@[simp] theorem sendLink_pr (i) :
    (s.sendLink p w a b).pr i = w.arr (p i) (s.pr i) := rfl

theorem linkedStack_sendLink : LinkedStack s (s.sendLink p w a b) p w :=
  ⟨a, fun _ => rfl, b, rfl, fun _ => rfl⟩

end Stack

theorem Map.LinkedStack.sendLink_eq {s : C.Stack ι} {t : D.Stack ι} {p : ι → F.Link} {w : F.Link}
    (h : Map.LinkedStack s t p w) :
    s.sendLink p w h.part_src h.src = t :=
  Stack.ext_inc _ _ (funext h.part_tgt) h.tgt (funext h.arr_inc)

end OAI.NumberTheory.BSD.RADCOM.Sheet

module
public import OAI.NumberTheory.EllipticRank.HX.MatrixZ
public import OAI.NumberTheory.EllipticRank.HX.LittleIndex

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Little
open Scale Harp UnionObj

/-- Arrow for the Little wire signature: value-moderate integer matrix. -/
abbrev Arr (A B : Wire G) := G.MatZ B.ix A.ix

section
attribute [local implicit_reducible] prod
variable (A B : Wire G)

def id : Arr A A := MatZ.id G _
def fst : Arr (prod A B) A := MatZ.pick G left
def snd : Arr (prod A B) B := MatZ.pick G right

variable {A B} {D : Wire G}

def pair (f : Arr D A) (g : Arr D B) : Arr D (prod A B) :=
  ⟨fork f.entry g.entry, by legal⟩

@[simp] theorem pair_left (f : Arr D A) (g : Arr D B) (i j) :
    pair f g (left i) j = f i j :=
  congrFun (fork_left f.entry g.entry i) j
@[simp] theorem pair_right (f : Arr D A) (g : Arr D B) (i j) :
    pair f g (right i) j = g i j :=
  congrFun (fork_right f.entry g.entry i) j

variable (A B)
def inl : Arr A (prod A B) := pair (id _) 0
def inr : Arr B (prod A B) := pair 0 (id _)

@[legal] theorem legal_id : Legal (@id G) := by unfold id; legal

@[legal] theorem legal_fst : Legal (@fst G) := by unfold fst; legal

@[legal] theorem legal_snd : Legal (@snd G) := by unfold snd; legal

@[legal] theorem legal_pair : Legal (@pair G) := by unfold pair; legal

@[legal] theorem legal_inl : Legal (@inl G) := by unfold inl; legal

@[legal] theorem legal_inr : Legal (@inr G) := by unfold inr; legal

variable {A B}
theorem fst_pair (f : Arr D A) (g : Arr D B) : (fst _ _).comp (pair f g) = f := by
  refine MatZ.eq_of_entries fun i j => ?_; simp [fst]

theorem snd_pair (f : Arr D A) (g : Arr D B) : (snd _ _).comp (pair f g) = g := by
  refine MatZ.eq_of_entries fun i j => ?_; simp [snd]

theorem sum_id (A B : Wire G) :
    (inl A B).comp (fst _ _) + (inr A B).comp (snd _ _) = id _ := by
  classical
  refine MatZ.eq_of_entries fun z y => ?_
  rw [MatZ.add_entry,MatZ.comp_entry,MatZ.comp_entry]
  rcases UnionObj.cases z with ⟨i,rfl⟩|⟨i,rfl⟩
  · simp [inl,inr,id]
    rw [Integer.sum_eq_single i _ _ _]
    · simp [fst]
    · intro j h; rw [ite_eq_right (Ne.symm h)]
    · legal
  · simp [inl,inr,id]
    rw [Integer.sum_eq_single i _ _ _]
    · simp [snd]
    · intro j h; rw [ite_eq_right (Ne.symm h)]
    · legal

end

open Classical

def eval (W : I → Wire G) (i : I) : Arr (pi W) (W i) :=
  if h : G.Small I ∧ Legal W then
    haveI := h.1; have := h.2
    MatZ.pick G (slot W h.2 i)
  else 0

def single (W : I → Wire G) (i : I) : Arr (W i) (pi W) :=
  (eval W i).transpose

def tuple {A : Wire G} {W : I → Wire G} (f : ∀ i, Arr A (W i)) : Arr A (pi W) :=
  if h : G.Small I ∧ Legal W ∧ Legal f then
    haveI := h.1; have := h.2.1; have := h.2.2
    ⟨fun z => f (splitSlot W h.2.1 z).1 (splitSlot W h.2.1 z).2, by legal⟩
  else 0

def diag (I : NSA.Obj.{0}) (A : Wire G) : Arr A (pi (fun _ : I => A)) :=
  tuple (fun _ => id A)

/-- Subtotal over an internal set of indices; `subtotal_copy` describes entries
  (small arity). -/
def subtotal (A : Wire G) (p : IPred I) : Arr (pi (fun _ : I => A)) A :=
  (tuple (fun i => if i ∈ p then id A else 0)).transpose

@[legal] theorem legal_eval : Legal (fun I [G.Small I] => @eval G I) := by
  legal_intro T I hI m hm W hW i hi
  simp only [eval,dite_eq_left (And.intro (m _) (hW.legal _))]
  legal

@[legal] theorem legal_tuple : Legal (fun I [G.Small I] => @tuple G I) := by
  legal_intro T I hI m hm A hA W hW f hf
  simp only [tuple,dite_eq_left (And.intro (m _) (And.intro (hW.legal _) (hf.legal _)))]
  legal

@[legal] theorem legal_single : Legal (fun I [G.Small I] => @single G I) := by unfold single; legal

@[legal] theorem legal_diag : Legal (fun I [G.Small I] => @diag G I) := by unfold diag; legal

@[legal] theorem legal_subtotal : Legal (fun I [G.Small I] => @subtotal G I) := by unfold subtotal; legal

variable [G.Small I] {A B : Wire G} {W : I → Wire G}

theorem eval_eq_pick (h : Legal W) (i : I) :
    eval W i = MatZ.pick G (slot W h i) (by legal) := by
  rw [eval,dite_eq_left ⟨inferInstance,h⟩]

theorem tuple_slot (h : Legal W) {f : ∀ i, Arr A (W i)}
    (hf : Legal f) (i : I) (j k) :
    tuple f (slot W h i j) k = f i j k := by
  rw [tuple,dite_eq_left ⟨inferInstance,h,hf⟩]
  exact congrArg (fun x : Σ i, (W i).ix => f x.1 x.2 k) (splitSlot_slot W h i j)

theorem eval_tuple {f : ∀ i, Arr A (W i)} {i : I}
    (h : Legal W) (hf : Legal f) :
    (eval W i).comp (tuple f) = f i := by
  refine MatZ.eq_of_entries fun j k => ?_
  rw [eval_eq_pick h,MatZ.pick_comp_entry,tuple_slot h hf]

theorem eval_single_self (h : Legal W) (i : I) :
    (eval W i).comp (single W i) = id _ := by
  refine MatZ.eq_of_entries fun j k => ?_
  simp [single,eval_eq_pick h,id]

theorem eval_single_ne (h : Legal W) {i j : I} (ne : j ≠ i) :
    (eval W j).comp (single W i) = 0 := by
  refine MatZ.eq_of_entries fun _ _ => ?_
  simp [single,eval_eq_pick h,slot_ne _ _ ne]

abbrev copy (A : Wire G) (i : I) := slot (fun _ => A) (by legal) i

theorem subtotal_copy (p : IPred I) (j) (i : I) (k) :
    subtotal A p j (copy A i k) = if i ∈ p ∧ k = j then 1 else 0 := by
  rw [subtotal,MatZ.transpose_entry,copy,tuple_slot _ (by legal)]
  by_cases h : i ∈ p <;> simp [h,id]

theorem subtotal_empty :
    subtotal (I := I) A IPred.emptyP = 0 := by
  refine MatZ.eq_of_entries fun j z => ?_
  obtain ⟨i,k,rfl⟩ := slot_cases _ (by legal) z
  rw [subtotal_copy]; simp

theorem subtotal_plus (A : Wire G) {p : IPred I} {i : I} (hi : i ∉ p) :
    subtotal A (IPred.plus i p) = eval (fun _ => A) i + subtotal A p := by
  refine MatZ.eq_of_entries fun j z => ?_
  obtain ⟨i',k,rfl⟩ := slot_cases _ (by legal) z
  rw [MatZ.add_entry,subtotal_copy,subtotal_copy,eval_eq_pick (by legal),MatZ.pick_entry]
  by_cases h : i' = i
  · subst i'; simp [hi,eq_comm]
  · rw [ite_eq_right (slot_ne _ _ (Ne.symm h) _ _)]
    simp [h]

abbrev codiag (I : NSA.Obj.{0}) (A : Wire G) := subtotal (I := I) A IPred.fullP

theorem codiag_copy (j) (i : I) (k) :
    codiag I A j (copy A i k) = if j = k then 1 else 0 := by
  rw [subtotal_copy]; simp [eq_comm]

theorem codiag_single (A : Wire G) (i : I) :
    (codiag I A).comp (single (fun _ => A) i) = id _ := by
  refine MatZ.eq_of_entries fun j k => ?_
  rw [single,eval_eq_pick (by legal),MatZ.comp_pick_transpose_entry,codiag_copy,id,MatZ.id_entry]

theorem block_copy (f : Arr A B) (i i' : I) (j k) :
    tuple (W := fun _ => B) (fun i => f.comp (eval (fun _ => A) i))
      (copy B i' j) (copy A i k) = if i' = i then f j k else 0 := by
  rw [tuple_slot _ (by legal),eval_eq_pick (by legal),MatZ.comp_entry,
    Integer.sum_eq_single k _ _ _]
  · rw [MatZ.pick_entry]
    by_cases h : i' = i
    · subst i'; simp [copy]
    · rw [ite_eq_right (slot_ne _ _ h _ _),mul_zero,ite_eq_right h]
  · intro k' hk
    rw [MatZ.pick_entry,ite_eq_right,mul_zero]
    by_cases h : i' = i
    · subst i'; exact mt (slot_inj ..).mp hk
    · exact slot_ne _ _ h _ _
  · legal

theorem comp_codiag (f : Arr A B) :
    f.comp (codiag I A) =
      (codiag I B).comp (tuple (fun i => f.comp (eval (fun _ => A) i))) := by
  refine MatZ.eq_of_entries fun j z => ?_
  obtain ⟨i,k,rfl⟩ := slot_cases _ (by legal) z
  trans f j k
  · rw [MatZ.comp_entry,Integer.sum_eq_single k _ _ _,codiag_copy,ite_eq_left rfl,mul_one]
    · intro k' h; rw [codiag_copy,ite_eq_right h,mul_zero]
    · legal
  · rw [MatZ.comp_entry,Integer.sum_eq_single (copy B i j) _ _ _,
      codiag_copy,ite_eq_left rfl,one_mul,block_copy,ite_eq_left rfl]
    · intro z h
      obtain ⟨i',j',rfl⟩ := slot_cases _ (by legal) z
      rw [codiag_copy,block_copy]
      by_cases e : i' = i
      · subst i'; rw [ite_eq_right (by rintro rfl; exact h rfl),zero_mul]
      · rw [ite_eq_right e,mul_zero]
    · legal

end Little
end OAI.NumberTheory.RankCircuits.HX

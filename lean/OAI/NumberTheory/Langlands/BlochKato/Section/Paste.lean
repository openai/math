module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Twists
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite disjoint pasting in a twist lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section
variable {D : DivSys}

def Separate (d e : D) : Prop := d ⊓ e = 0

variable {d e f : D} {ι : Type*} {g : ι → D} {s t : Finset ι}

namespace Separate

lemma symm (h : Separate d e) : Separate e d := (inf_comm ..).trans h
lemma left (h : Separate d e) : 0 ≤ d := Eq.trans_le (Eq.symm h) inf_le_left
lemma right (h : Separate d e) : 0 ≤ e := h.symm.left
lemma zero_right (h : 0 ≤ d) : Separate d 0 := inf_eq_right.mpr h
lemma zero_left (h : 0 ≤ d) : Separate 0 d := (zero_right h).symm

lemma mono (h : Separate d e) (hf : 0 ≤ f) (le : f ≤ d) : Separate f e :=
  le_antisymm ((inf_le_inf le le_rfl).trans_eq h) (le_inf hf h.right)

lemma add (h : Separate d e) (i : Separate d f) : Separate d (e+f) := by
  refine le_antisymm ?_ (le_inf h.left (add_nonneg h.right i.right))
  rw [← zero_add (0:D)]
  nth_rewrite 1 [← i]
  rw [← h, inf_add, add_inf, add_inf, add_comm f e]
  exact le_inf (le_inf (inf_le_left.trans (le_add_of_nonneg_left h.left))
    (inf_le_left.trans (le_add_of_nonneg_right h.right)))
    (le_inf (inf_le_left.trans (le_add_of_nonneg_left i.right)) inf_le_right)

lemma sum (hd : 0 ≤ d) (h : ∀ i ∈ s, Separate d (g i)) : Separate d (∑ i ∈ s, g i) :=
  Finset.sum_induction g _ (fun _ _ => add) (zero_right hd) h

end Separate
/-- Pairwise disjoint nonnegative family. -/
structure Split (s : Finset ι) (g : ι → D) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ g i
  apart : (s : Set ι).Pairwise fun i j => Separate (g i) (g j)

namespace Split

lemma mono (h : Split s g) (ht : t ⊆ s) : Split t g :=
  ⟨fun i hi => h.nonneg i (ht hi), fun _ hi _ hj => h.apart (ht hi) (ht hj)⟩

lemma total (h : Split s g) : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg h.nonneg

lemma le_total (h : Split s g) {i} (hi : i ∈ s) : g i ≤ ∑ j ∈ s, g j :=
  Finset.single_le_sum h.nonneg hi

variable [DecidableEq ι] {i : ι}

lemma tail (h : Split (insert i s) g) : Split s g := h.mono (Finset.subset_insert _ _)

lemma head (h : Split (insert i s) g) (hi : i ∉ s) : Separate (g i) (∑ j ∈ s, g j) :=
  Separate.sum (h.nonneg _ (Finset.mem_insert_self ..)) fun _ hj =>
    h.apart (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm

end Split

variable {M : Type} [Lattice M] [Twists M D]
variable {o x y z w : M}

/-- Agreement along d, i.e. up to modifications supported away from d. -/
def Here (d : D) (x y : M) : Prop := ∃ e, Separate d e ∧ Near e x y

namespace Here
lemma refl (h : 0 ≤ d) (x : M) : Here d x x := ⟨0,.zero_right h,.refl x⟩

lemma nonneg (h : Here d x y) : 0 ≤ d := h.choose_spec.1.left

lemma symm (h : Here d x y) : Here d y x := by
  obtain ⟨_,a,h⟩ := h
  exact ⟨_,a,h.symm⟩

lemma mono (h : Here d x y) (he : 0 ≤ e) (le : e ≤ d) : Here e x y := by
  obtain ⟨_,a,h⟩ := h
  exact ⟨_,a.mono he le,h⟩

lemma both (h : Here d x y) (i : Here d z w) :
    ∃ e, Separate d e ∧ Near e x y ∧ Near e z w := by
  obtain ⟨_,a,h⟩ := h
  obtain ⟨_,b,i⟩ := i
  exact ⟨_,a.add b, h.mono (le_add_of_nonneg_right b.right), i.mono (le_add_of_nonneg_left a.right)⟩

lemma trans (h : Here d x y) (i : Here d y z) : Here d x z := by
  obtain ⟨_,a,h,i⟩ := h.both i
  exact ⟨_,a,h.trans i⟩

lemma inf (h : Here d x y) (i : Here d z w) : Here d (x ⊓ z) (y ⊓ w) := by
  obtain ⟨_,a,h,i⟩ := h.both i
  exact ⟨_,a,h.inf i a.right⟩

lemma sup (h : Here d x y) (i : Here d z w) : Here d (x ⊔ z) (y ⊔ w) := by
  obtain ⟨_,a,h,i⟩ := h.both i
  exact ⟨_,a,h.sup i a.right⟩
lemma tw (h : Here d x y) (f : D) : Here d (twist f x) (twist f y) := by
  obtain ⟨_,a,h⟩ := h
  exact ⟨_,a,h.tw f⟩

lemma add (h : Here d x y) (i : Here e x y) : Here (d+e) x y := by
  obtain ⟨_,a,h⟩ := h
  obtain ⟨_,b,i⟩ := i
  have h₀ := le_inf a.right b.right
  exact ⟨_, ((a.symm.mono h₀ inf_le_left).add (b.symm.mono h₀ inf_le_right)).symm,
    h.both i a.right b.right⟩

lemma sum (h : ∀ i ∈ s, Here (g i) x y) (base : Here 0 x y) : Here (∑ i ∈ s,g i) x y :=
  Finset.sum_induction g (fun d => Here d x y) (fun _ _ => add) base h

lemma eq (h : Here d x y) (n : Near d x y) : x = y := by
  obtain ⟨_,a,h⟩ := h
  exact n.eq h a

lemma eq_sum (h : ∀ i ∈ s, Here (g i) x y) (n : Near (∑ i ∈ s,g i) x y) : x = y :=
  (sum h ⟨_, .zero_left (Finset.sum_nonneg fun i hi => (h i hi).nonneg), n⟩).eq n

end Here

lemma Near.here (n : Near d x y) (a : Separate e d) : Here e x y := ⟨_,a,n⟩

/-- Pasting: started at o, end z supported inside patches, agrees with each piece. -/
structure Paste (o : M) (s : Finset ι) (g : ι → D) (X : ι → M) (z : M) : Prop where
  near : Near (∑ i∈s,g i) o z
  here : ∀ i ∈ s, Here (g i) (X i) z

variable {X Y : ι → M} {i : ι}

namespace Paste

lemma unique (p : Paste o s g X z) (q : Paste o s g X w) : z = w :=
  Here.eq_sum (fun i hi => (p.here i hi).symm.trans (q.here i hi)) (p.near.symm.trans q.near)

lemma empty : Paste o ∅ g X o := ⟨.refl _,by simp⟩

lemma refl (h : Split s g) (o : M) : Paste o s g (fun _ => o) o :=
  ⟨.refl _,fun i hi => .refl (h.nonneg i hi) _⟩

lemma congr (p : Paste o s g X z) (xy : ∀ i ∈ s, Here (g i) (Y i) (X i)) :
    Paste o s g Y z :=
  ⟨p.near, fun i hi => (xy i hi).trans (p.here i hi)⟩

lemma inf (p : Paste o s g X z) (q : Paste o s g Y w) : Paste o s g (X ⊓ Y) (z ⊓ w) where
  here i hi := (p.here i hi).inf (q.here i hi)
  near := by
    simpa using p.near.inf q.near (Finset.sum_nonneg fun i hi => (p.here i hi).nonneg)

lemma sup (p : Paste o s g X z) (q : Paste o s g Y w) : Paste o s g (X ⊔ Y) (z ⊔ w) where
  here i hi := (p.here i hi).sup (q.here i hi)
  near := by
    simpa using p.near.sup q.near (Finset.sum_nonneg fun i hi => (p.here i hi).nonneg)
lemma le (p : Paste o s g X z) (q : Paste o s g Y w) (h : ∀ i ∈ s, X i ≤ Y i) : z ≤ w := by
  rw [← inf_eq_left]
  refine ((p.inf q).congr (Y:=X) ?_).unique p
  intro i hi
  change Here _ _ (_ ⊓ _)
  rw [inf_eq_left.mpr (h i hi)]
  exact .refl (p.here i hi).nonneg _

lemma tw (p : Paste o s g X z) (f : D) :
    Paste (twist f o) s g (twist f ∘ X) (twist f z) :=
  ⟨p.near.tw f, fun i hi => (p.here i hi).tw f⟩

lemma insert [DecidableEq ι] (p : Paste o s g X y)
    (h : Split (insert i s) g) (hi : i ∉ s) (n : Near (g i) o (X i))
    (g' : Glue (g i) (∑ j∈s,g j) (X i) y z) :
    Paste o (insert i s) g X z where
  near := by
    rw [Finset.sum_insert hi]
    exact g'.near (h.head hi).left (h.head hi).right n
  here j hj := by
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact g'.1.here (h.head hi)
    · exact (p.here j hj).trans (g'.2.here
        ((h.head hi).symm.mono (h.tail.nonneg j hj) (h.tail.le_total hj)))

lemma existsz (h : Split s g) (n : ∀ i ∈ s, Near (g i) o (X i)) : ∃ z, Paste o s g X z := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨_,empty⟩
  | @insert i s hi ih =>
    obtain ⟨_,p⟩ := ih h.tail fun j hj => n j (Finset.mem_insert_of_mem hj)
    have a := n i (Finset.mem_insert_self ..)
    exact ⟨_,p.insert h hi a (a.glue_spec p.near (h.head hi).left (h.head hi).right)⟩

end Paste

open Classical in
def paste (o : M) (s : Finset ι) (g : ι → D) (X : ι → M) : M :=
  if h : ∃ z, Paste o s g X z then h.choose else o

lemma paste_spec (h : Split s g) (n : ∀ i ∈ s, Near (g i) o (X i)) :
    Paste o s g X (paste o s g X) := by
  rw [paste,dite_eq_left (Paste.existsz h n)]
  exact (Paste.existsz h n).choose_spec

lemma Paste.eq (p : Paste o s g X z) : paste o s g X = z := by
  have h := Exists.intro z p
  rw [paste,dite_eq_left h]
  exact h.choose_spec.unique p

@[simp] lemma paste_empty : paste o ∅ g X = o := Paste.empty.eq

lemma paste_insert [DecidableEq ι] (hi : i ∉ s) (h : Split (insert i s) g)
    (n : ∀ j ∈ insert i s, Near (g j) o (X j)) :
    paste o (insert i s) g X = glue (g i) (∑ j∈s,g j) (X i) (paste o s g X) := by
  have p := paste_spec h.tail fun j hj => n j (Finset.mem_insert_of_mem hj)
  have a := n i (Finset.mem_insert_self ..)
  exact (p.insert h hi a (a.glue_spec p.near (h.head hi).left (h.head hi).right)).eq

end OAI.NumberTheory.Langlands.BlochKato.Section

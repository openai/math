module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Canonical stacks

Built exclusively from binary sums, zero, and one fixed choice of ordering on each finite type.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace Ob
variable {X Y : C.Ob} {s : Finset ι} {f : ι → C.Arr}

theorem sum_apply
    (hf : ∀ i ∈ s, f i :ₒ X ⟶ Y) (x : C.El) :
    X.sum Y s f x = ∑ i ∈ s, f i x := by
  change (∑ i ∈ s, (Y.id ⊚ f i ⊚ X.id).run) x = _
  rw [AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (hf i hi).src, ← (hf i hi).tgt]
  change C.pr _ (f i (C.pr _ x)) = _
  rw [C.src_rule (f i).good]
  exact C.pr_self _ (C.tgt_rule (f i).good x)

theorem sumAll_eq [Fintype ι] (X Y : C.Ob) (f : ι → C.Arr) :
    X.sumAll Y f = X.sum Y Finset.univ f := by
  unfold sumAll
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

theorem sumAll_apply [Fintype ι]
    (hf : ∀ i, f i :ₒ X ⟶ Y) (x : C.El) :
    X.sumAll Y f x = ∑ i, f i x := by rw [sumAll_eq, sum_apply (fun i _ => hf i)]
end Ob

namespace Stack

private theorem arr_ext {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x : C.El, f x = g x) : f = g := by
  have h' : f.run = g.run := AddMonoidHom.ext h
  rcases f with ⟨⟩
  rcases g with ⟨⟩
  cases hs; cases ht; cases h'; rfl

theorem pr_inc_apply [Finite ι] (s : C.Stack ι) (i j : ι) [Decidable (i = j)] (x : C.El) :
    s.pr i (s.inc j x) = if i = j then (s.part i).id x else 0 := by
  change (s.pr i ⊚ s.inc j) x = _
  split
  · subst j
    rw [s.pr_inc]
  · rw [s.pr_inc_ne ‹_›]; rfl

theorem sum_inc_pr_apply [Fintype ι] (s : C.Stack ι) (x : C.El) :
    ∑ i, s.inc i (s.pr i x) = s.total.id x := by
  rw [← s.sum_inc_pr, Ob.sumAll_apply (f := fun i => s.inc i ⊚ s.pr i)
    (fun i => ⟨(s.pr_on i).src, (s.inc_on i).tgt⟩)]
  rfl

/-- Elementwise stack criterion. -/
def ofElem [Fintype ι] [DecidableEq ι]
    (part : ι → C.Ob) (total : C.Ob) (inc pr : ι → C.Arr)
    (hi : ∀ i, inc i :ₒ part i ⟶ total)
    (hp : ∀ i, pr i :ₒ total ⟶ part i)
    (hpi : ∀ i j x, pr i (inc j x) = if i = j then (part i).id x else 0)
    (hs : ∀ x, ∑ i, inc i (pr i x) = total.id x) : C.Stack ι where

  part := part
  total := total
  inc := inc
  pr := pr
  inc_on := hi
  pr_on := hp
  pr_inc i := by
    refine arr_ext (hi i).src (hp i).tgt fun x => ?_
    exact (hpi i i x).trans (ite_eq_left rfl)
  pr_inc_ne {i j} h := by
    refine arr_ext (hi j).src (hp i).tgt fun x => ?_
    exact (hpi i j x).trans (ite_eq_right h)
  sum_inc_pr := by
    refine arr_ext rfl rfl fun x => ?_
    rw [Ob.sumAll_apply (f := fun i => inc i ⊚ pr i)
      (fun i => ⟨(hp i).src, (hi i).tgt⟩)]
    exact hs x

/-- Change the index set of a decomposition. -/
def reindex [Finite ι] [Finite κ] (s : C.Stack ι) (e : κ ≃ ι) : C.Stack κ :=
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  ofElem (fun i => s.part (e i)) s.total (fun i => s.inc (e i)) (fun i => s.pr (e i))
    (fun i => s.inc_on (e i)) (fun i => s.pr_on (e i))
    (fun i j x => by simp only [pr_inc_apply, e.injective.eq_iff])
    (fun x => (e.sum_comp (fun i => s.inc i (s.pr i x))).trans (s.sum_inc_pr_apply x))

/-- Change the pieces by definitional conveniences. -/
def copy [Finite ι] (s : C.Stack ι) (p : ι → C.Ob) (h : s.part = p) : C.Stack ι where
  part := p
  total := s.total
  inc := s.inc
  pr := s.pr
  inc_on := h ▸ s.inc_on
  pr_on := h ▸ s.pr_on
  pr_inc := h ▸ s.pr_inc
  pr_inc_ne hp := h ▸ s.pr_inc_ne hp
  sum_inc_pr := s.sum_inc_pr

def nil (C : Sheet) : C.Stack (Fin 0) :=
  ofElem Fin.elim0 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun x => by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      have h := C.pr_mem C.zero x
      rw [C.fiber_zero] at h
      exact (AddSubgroup.mem_bot.mp h).symm)

/-- Prepend an object using a binary direct sum. -/
def cons {n : ℕ} (X : C.Ob) (s : C.Stack (Fin n)) : C.Stack (Fin (n+1)) :=
 let Y := s.total
 ofElem (Fin.cases X s.part) (X ⊞ Y)
   (Fin.cases (X.inl Y) (fun i => X.inr Y ⊚ s.inc i))
   (Fin.cases (X.fst Y) (fun i => s.pr i ⊚ X.snd Y))
   (fun i => by
      cases i using Fin.cases
      · exact ⟨rfl, rfl⟩
      · exact ⟨(s.inc_on _).src, rfl⟩)
   (fun i => by
      cases i using Fin.cases
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, (s.pr_on _).tgt⟩)
   (fun i j x => by
      cases i using Fin.cases <;> cases j using Fin.cases
      · rw [ite_eq_left rfl]
        change C.fst X Y (C.inl X Y x) = C.pr X x
        simpa only [map_zero, add_zero] using C.fst_pair X Y x 0
      · rename_i j
        rw [ite_eq_right (Fin.succ_ne_zero j).symm]
        change C.fst X Y (C.inr X Y (s.inc j x)) = 0
        simpa only [map_zero, zero_add] using C.fst_pair X Y 0 (s.inc j x)
      · rename_i i
        rw [ite_eq_right (Fin.succ_ne_zero i)]
        have h : C.snd X Y (C.inl X Y x) = 0 := by
          simpa only [map_zero, add_zero] using C.snd_pair X Y x 0
        change s.pr i (C.snd X Y (C.inl X Y x)) = 0
        rw [h, map_zero]
      · rename_i i j
        have h (z : C.El) : C.snd X Y (C.inr X Y z) = C.pr Y z := by
          simpa only [map_zero, zero_add] using C.snd_pair X Y 0 z
        change s.pr i (C.snd X Y (C.inr X Y (s.inc j x))) = _
        have h' (z : C.El) : s.pr i (C.pr Y z) = s.pr i z := by
          simpa only [(s.pr_on i).src] using C.src_rule (s.pr i).good z
        rw [h, h', s.pr_inc_apply]
        simp)
   (fun x => by
      rw [Fin.sum_univ_succ]
      change C.inl X Y (C.fst X Y x) +
        ∑ i, C.inr X Y (s.inc i (s.pr i (C.snd X Y x))) = _
      rw [← map_sum, s.sum_inc_pr_apply]
      change C.inl X Y (C.fst X Y x) + C.inr X Y (C.pr Y (C.snd X Y x)) = _
      rw [C.src_rule (C.inr_rule X Y)]
      exact C.pair_fst_snd X Y x)

def fin : ∀ {n}, (Fin n → C.Ob) → C.Stack (Fin n)
  | 0, _ => nil C
  | _+1, X => cons (X 0) (fin (fun i => X i.succ))

@[simp] lemma fin_part {n} (X : Fin n → C.Ob) : (fin X).part = X := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [fin]
    funext i
    cases i using Fin.cases
    · rfl
    · exact congrFun (ih (fun i => X i.succ)) _

end Stack

/-- Canonical direct sum, using one fixed ordering on each index type. -/
def stack [Finite ι] (X : ι → C.Ob) : C.Stack ι :=
  let e := Finite.equivFin ι
  ((Stack.fin fun i => X (e.symm i)).reindex e).copy X <| by
    funext i
    change (Stack.fin _).part (e i) = _
    rw [Stack.fin_part, e.symm_apply_apply]

@[simp] lemma stack_part [Finite ι] (X : ι → C.Ob) : (stack X).part = X := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet

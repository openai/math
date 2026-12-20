module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Amp
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.GrAssign
public import OAI.NumberTheory.BSD.RADCOM.Selector.StackDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.SelDefs
import OAI.NumberTheory.BSD.RADCOM.Selector.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Sel
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Split

/-!
# Projection loss after grading

Kernel length formula. No chain or endpoint regularity needed.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet}

public theorem C11.siteLoss_nonneg {α : Type*} [C.Length] (W : C.Ob)
    (S : Finset α) (A : C.Cut) (R : Finset α) {U V : C.Cut} (h : U ≤ V) :
    0 ≤ siteLoss W S A R U V := by
  unfold siteLoss
  refine sub_nonneg.mpr (len_mono (inf_le_inf_left _ ((W.colsStack S).box_mono fun i => ?_)))
  split <;> trivial

namespace Sheet.Ob

variable (W : C.Ob) {α : Type*} {S R : Finset α}

public theorem ker_colsRes (h : R ⊆ S) [DecidablePred (· ∈ R)] :
    (W.colsRes h).ker =
      (W.colsStack S).box (fun i => if i.val ∈ R then ⊥ else W.full) := by
  apply Cut.ext
  intro x
  rw [mem_ker_colsRes, Stack.mem_box]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  split
  · next h => exact (imp_iff_right h)
  · next h => exact iff_of_true (fun e => (h e).elim) (((W.colsStack S).pr_on i).apply_mem x)

end Sheet.Ob
namespace Sheet.Fil

variable {γ : Type} [Finite γ] (f : C.Fil γ)

public theorem selector_cols (ι : Type*) [Finite ι] :
    f.stack.selector.cols ι = (f.cols ι).stack.selector := by
  refine Selector.ext_cut fun E => ?_
  change _ ≤ (f.cols ι).stack.selector.cut E
  rw [Selector.cut_cols, f.stack.cut_selector, (f.cols ι).stack.cut_selector]
  rw [← (f.stack.total.colsStack ι).transp_box (fun _ => f.stack)
    (fun j => (f.stack.part j).colsStack ι) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ j => if j ∈ E then (f.stack.part j).full else ⊥)]
  refine (f.cols ι).stack.box_mono (fun j => ?_)
  split
  · exact Stack.box_le_full _ _
  · exact (Stack.box_bot _).le

public theorem stable_cut (U : C.Cut) :
    f.stack.selector.Stable (f.cut U) :=
  f.stack.stable_selector_box _

public theorem stable_cut_cols (ι : Type*) [Finite ι] (U : C.Cut) :
    (f.stack.selector.cols ι).Stable ((f.cols ι).cut U) :=
  (f.selector_cols ι).symm ▸ (f.cols ι).stable_cut U

variable {f}

namespace Valid
variable (hf : f.Valid)
include hf

private theorem pull_sel (E : Set γ) [DecidablePred (· ∈ E)] (i : γ) :
    f.pull i (f.stack.selector.cut E) = if i ∈ E then f.hi i else f.lo i := by
  rw [f.stack.cut_selector, f.pull_box]
  rotate_left
  · intro j; split
    · exact le_rfl
    · exact bot_le
  split
  · rw [← hf.obj i]; exact (hf.cell i).pull_full
  · rw [Slice.pull_bot]

variable [C.Length]

private theorem len_inter [Fintype γ] (A : C.Cut) {V : C.Cut}
    (hv : f.stack.Split V) :
    len (f.cut A ⊓ V) =
      ∑ i, (len (A ⊓ f.pull i V) - len (A ⊓ f.lo i)) := by
  rw [hf.len_split ((f.split_cut A).inf hv)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf.pull_inf _ (f.split_cut A) hv, hf.pull_cut]
  have hl := f.lo_le_pull i V
  have hh := f.pull_le_hi i V
  rw [sup_comm, sup_inf_assoc_of_le _ hl, inf_assoc, inf_eq_right.mpr hh]
  rw [sub_eq_sub_iff_add_eq_add, ← show A ⊓ f.pull i V ⊓ f.lo i = A ⊓ f.lo i by
    rw [inf_assoc, inf_eq_right.mpr hl]]
  rw [sup_comm, add_comm, len_val]

public theorem site_loss [Fintype γ] {α : Type*} {S R : Finset α}
    (E : Set γ) [DecidablePred (· ∈ E)] (A : C.Cut) (h : R ⊆ S) :
    len (((f.stack.selector E).cols S).arr.map ((f.cols S).cut A) ⊓
        (f.gr.colsRes h).ker)
    = ∑ i, if i ∈ E then C11.siteLoss f.base S A R (f.lo i) (f.hi i) else 0 := by
  let V (s : S) := if s.val ∈ R then (⊥ : C.Cut) else f.stack.selector.cut E
  have hv (s : S) : f.stack.Split (V s) := by
    dsimp [V]
    split
    · exact f.stack.split_bot
    · rw [f.stack.cut_selector]
      exact f.stack.split_box _
  have eq : (f.stack.selector.cols S).cut E ⊓ (f.gr.colsRes h).ker =
      (f.gr.colsStack S).box V := by
    rw [Selector.cut_cols, Ob.ker_colsRes, ← Stack.box_inf]
    refine congrArg (f.gr.colsStack S).box (funext fun s => ?_)
    dsimp [V]
    split
    · exact inf_bot_eq _
    · exact inf_eq_left.mpr (f.stack.selector.cut_le_full E)
  have b := (hf.cols_spec S).toBundle
  rw [← Selector.cols_event, (f.stable_cut_cols S A).map_eq, inf_assoc, eq,
    b.total.len_inter A (b.split_box hv)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.pull_box, b.lo i]
  have hp (s : S) : f.pull i (V s) =
      if s.val ∈ R then f.lo i else if i ∈ E then f.hi i else f.lo i := by
    dsimp [V]
    split
    · rw [Fil.pull_bot]
    · exact hf.pull_sel E i
  by_cases hi : i ∈ E
  · simp only [hp, ite_eq_left hi]
    rfl
  · simp only [hp, ite_eq_right hi, ite_self, sub_self]

end Valid
end Sheet.Fil
end OAI.NumberTheory.BSD.RADCOM

module
import OAI.NumberTheory.BSD.RADCOM.Cat.Image
import Mathlib.Tactic.LinearCombination
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic

/-!
# Joint rank under separation

A family of maps out of X is separated if each image can be produced
independently by some cut, so that the jointly accessible image is the
product. We work with the joint kernel rather than a product target.

If all maps in a subset factor through an epic q, their ranks sum to
the size of q's target minus the size of q's image of the joint kernel.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankVar

open Sheet
variable {C : Sheet} {I : Type*}

/-- Kernel of joint map. -/
def joint (X : C.Ob) (f : I → C.Arr) (s : Finset I) : C.Cut :=
  s.fold (· ⊓ ·) X.full (fun i => (f i).ker)

theorem le_joint {X : C.Ob} {f : I → C.Arr} {s : Finset I} {U : C.Cut} :
    U ≤ joint X f s ↔ U ≤ X.full ∧ ∀ i ∈ s, U ≤ (f i).ker := by
  classical
  unfold joint
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.fold_insert hi, le_inf_iff, ih, Finset.forall_mem_insert]
    tauto

theorem joint_le (X : C.Ob) (f : I → C.Arr) (s : Finset I) :
    joint X f s ≤ X.full := (le_joint.mp le_rfl).1

/-- Independent accessibility. -/
structure Separate (X : C.Ob) (f : I → C.Arr) : Prop where
  src (i) : (f i).src = X
  can (i) : ∃ K : C.Cut, K ≤ X.full ∧ (f i).im ≤ (f i).map K ∧
    ∀ j, j ≠ i → K ≤ (f j).ker

namespace Separate

variable {X : C.Ob} {f : I → C.Arr}

/-- Construct from maps from bigger source. -/
theorem of_sep (hf : ∀ i, (f i).src = X)
    {r : C.Arr} (hr : r.tgt = X) (he : r.Epi)
    (d : I → C.Arr) (hd : ∀ i, (d i).tgt = X)
    (diag : ∀ i, f i ⊚ d i = f i ⊚ r)
    (off : ∀ i j, i ≠ j → f i ⊚ d j = (d j).src.zero (f i).tgt) :
    Separate X f where
  src := hf
  can i := by
    refine ⟨(d i).im, hd i ▸ (d i).im_le_full, ?_, ?_⟩
    · rw [← Arr.im_comp, diag, Arr.im_comp, show r.im = r.tgt.full from he,
        hr, Arr.map_full (hf _)]
    · intro j hj
      exact (Arr.comp_eq_zero_iff ((hd i).trans (hf j).symm)).mp (off j i hj)

variable (h : Separate X f)
include h

theorem im_joint {s : Finset I} {i} (hi : i ∉ s) :
    (f i).map (joint X f s) = (f i).im := by
  obtain ⟨K,hK,hmap,hker⟩ := h.can i
  refine le_antisymm ((f i).map_le_im _) (hmap.trans ((f i).map_mono ?_))
  exact le_joint.mpr ⟨hK, fun j hj => hker j (by rintro rfl; contradiction)⟩

variable (ℓ : C.LocLen)

theorem sum_joint (hl : ℓ.Local X.full) (s : Finset I) :
    ∑ i ∈ s, ℓ.arr (f i) = ℓ.obj X - ℓ (joint X f s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [joint, LocLen.obj]
  | @insert i s hi ih =>
    have hj : joint X f s ≤ X.full := joint_le ..
    have hm := ℓ.map (f i) (hl.of_le hj) (by rwa [h.src])
    rw [h.im_joint hi] at hm
    rw [Finset.sum_insert hi, ih, LocLen.arr]
    unfold joint at *
    rw [Finset.fold_insert hi, inf_comm]
    linear_combination hm

/-- In particular, sum of ranks is bounded by length of source. -/
theorem sum_le (hl : ℓ.Local X.full) (s : Finset I) :
    ∑ i ∈ s, ℓ.arr (f i) ≤ ℓ.obj X := by
  rw [h.sum_joint ℓ hl]
  exact sub_le_self _ (ℓ.nonneg (hl.of_le (joint_le ..)))

theorem sum_epi (hl : ℓ.Local X.full) {s : Finset I}
    {q : C.Arr} {Y} (onq : q :ₒ X ⟶ Y) (hq : q.Epi)
    (fact : ∀ i ∈ s, q.ker ≤ (f i).ker) :
    ∑ i ∈ s, ℓ.arr (f i) = ℓ.obj Y - ℓ (q.map (joint X f s)) := by
  rcases onq with ⟨rfl,rfl⟩
  have hj := le_joint.mpr ⟨q.ker_le_full, fact⟩
  have hm := ℓ.map q (hl.of_le (joint_le q.src f s)) (joint_le ..)
  rw [inf_of_le_right hj] at hm
  rw [h.sum_joint ℓ hl, ← ℓ.arr_of_epi hq]
  unfold LocLen.obj LocLen.arr
  linear_combination hm - ℓ.ker_add_im q hl

end Separate
end OAI.NumberTheory.BSD.RADCOM.RankVar

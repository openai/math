module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt

/-! Block matrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


open Ob Arr Cut
namespace Stack

variable {ρ : Type*}
  {M : κ → ι → C.Arr} {a : C.Arr}

section
variable [Finite ι] [Finite κ] [Finite ρ]
  (s : C.Stack ι) (t : C.Stack κ) (u : C.Stack ρ)
  {X : C.Ob}

theorem mat_eq_lift (M : κ → ι → C.Arr) :
    s.mat t M = t.lift s.total fun i => s.desc (t.part i) (M i) := rfl

theorem pr_mat (M : κ → ι → C.Arr) (i : κ) :
    t.pr i ⊚ s.mat t M = s.desc (t.part i) (M i) := by
  rw [mat_eq_lift, pr_lift]
  exact fun _ => by wt

theorem mat_inc (M : κ → ι → C.Arr) (j : ι) :
    s.mat t M ⊚ s.inc j = t.lift (s.part j) fun i => M i j := by
  refine t.pr_ext (X := s.part j) (by wt) (by wt) fun i => ?_
  rw [← comp_assoc, pr_mat, desc_inc', pr_lift']

theorem mat_eq_desc (M : κ → ι → C.Arr) :
    s.mat t M = s.desc t.total fun j => t.lift (s.part j) fun i => M i j := by
  refine s.inc_ext (mat_on ..) (by wt) fun j => ?_
  rw [mat_inc, desc_inc]
  exact fun _ => by wt

theorem pr_mat_inc (hM : ∀ i j, M i j :ₒ s.part j ⟶ t.part i) (i : κ) (j : ι) :
    t.pr i ⊚ s.mat t M ⊚ s.inc j = M i j := by
  rw [← comp_assoc, pr_mat, desc_inc s (hM i)]


theorem eq_mat_iff (hM : ∀ i j, M i j :ₒ s.part j ⟶ t.part i)
    (ha : a :ₒ s.total ⟶ t.total) :
    a = s.mat t M ↔ ∀ i j, t.pr i ⊚ a ⊚ s.inc j = M i j := by
  constructor
  · rintro rfl; exact s.pr_mat_inc t hM
  intro h
  exact s.block_ext t ha (by wt) fun i j => by rw [pr_mat_inc s t hM, h]

theorem mat_entries (ha : a :ₒ s.total ⟶ t.total) :
    (s.mat t fun i j => t.pr i ⊚ a ⊚ s.inc j) = a := by
  symm
  rw [eq_mat_iff]
  · exact fun _ _ => rfl
  · exact fun _ _ => by wt
  · exact ha

theorem mat_lift {f : ι → C.Arr}
    (M : κ → ι → C.Arr) (hf : ∀ j, f j :ₒ X ⟶ s.part j) :
    s.mat t M ⊚ s.lift X f =
      t.lift X fun i => X.sumAll (t.part i) fun j => M i j ⊚ f j := by
  rw [mat_eq_lift, lift_comp _ (lift_on ..)]
  simp only [desc_lift s _ _ hf]

theorem desc_mat (X : C.Ob) (g : κ → C.Arr)
    (hM : ∀ i j, M i j :ₒ s.part j ⟶ t.part i) :
    t.desc X g ⊚ s.mat t M =
      s.desc X fun j => (s.part j).sumAll X fun i => g i ⊚ M i j := by
  rw [mat_eq_desc, comp_desc _ (desc_on ..)]
  apply congrArg (s.desc X)
  funext j
  rw [desc_lift]
  exact fun i => hM i j


theorem mat_comp_mat (N : ρ → κ → C.Arr)
    (hM : ∀ i j, M i j :ₒ s.part j ⟶ t.part i) :
    t.mat u N ⊚ s.mat t M =
      s.mat u fun i j => (s.part j).sumAll (u.part i) fun k => N i k ⊚ M k j := by
  rw [mat_eq_lift, lift_comp _ (mat_on ..)]
  simp only [desc_mat s t _ _ hM]
  rfl

theorem diag_mat (t' : C.Stack κ) {g : κ → C.Arr}
    (hg : ∀ i, g i :ₒ t.part i ⟶ t'.part i) (M : κ → ι → C.Arr) :
    t.diag t' g ⊚ s.mat t M = s.mat t' fun i j => g i ⊚ M i j := by
  rw [mat_eq_desc, comp_desc _ (diag_on ..), mat_eq_desc]
  simp only [diag_lift t t' hg]

theorem mat_diag (s' : C.Stack ι) (M : κ → ι → C.Arr)
    {f : ι → C.Arr} (hf : ∀ j, f j :ₒ s.part j ⟶ s'.part j) :
    s'.mat t M ⊚ s.diag s' f = s.mat t fun i j => M i j ⊚ f j := by
  rw [mat_eq_lift, lift_comp _ (diag_on ..), mat_eq_lift]
  simp only [desc_diag s s' _ _ hf]

theorem lift_desc {g : κ → C.Arr}
    (hg : ∀ i, g i :ₒ X ⟶ t.part i) (f : ι → C.Arr) :
    t.lift X g ⊚ s.desc X f = s.mat t fun i j => g i ⊚ f j := by
  rw [mat_eq_lift, lift_comp _ (desc_on ..)]
  apply congrArg (t.lift _)
  funext i
  rw [comp_desc _ (hg i)]


theorem diag_eq_mat [DecidableEq ι] (s' : C.Stack ι) {f : ι → C.Arr}
    (hf : ∀ i, f i :ₒ s.part i ⟶ s'.part i) :
    s.diag s' f =
      s.mat s' fun i j => if i = j then f i else (s.part j).zero (s'.part i) := by
  rw [eq_mat_iff]
  · intro i j
    rw [← comp_assoc, pr_diag s s' hf, comp_assoc]
    split
    · subst j; rw [pr_inc, comp_id (hf i).src]
    · rw [pr_inc_ne _ ‹_›, comp_zero, (hf i).tgt]
  · intro i j
    split
    · subst j; exact hf i
    · wt
  · wt

theorem id_eq_mat [DecidableEq ι] :
    s.total.id =
      s.mat s fun i j => if i = j then (s.part i).id else (s.part j).zero (s.part i) := by
  rw [← s.diag_id, diag_eq_mat]
  exact fun _ => by wt

theorem reindex_mat {α : Type*} [Finite α] (d : ρ ≃ ι) (e : α ≃ κ) (M : κ → ι → C.Arr) :
    (s.reindex d).mat (t.reindex e) (fun i j => M (e i) (d j)) = s.mat t M := by
  rw [mat_eq_lift, mat_eq_lift]
  simp only [reindex_part, reindex_total, reindex_desc]
  exact t.reindex_lift e _ (fun i => s.desc (t.part i) (M i))

theorem map_mat_box_le_iff (hM : ∀ i j, M i j :ₒ s.part j ⟶ t.part i)
    (U : ι → C.Cut) (V : κ → C.Cut) :
    (s.mat t M).map (s.box U) ≤ t.box V ↔ ∀ i j, (M i j).map (U j) ≤ V i := by
  rw [map_box_le_box_iff _ _ rfl]
  simp only [pr_mat_inc s t hM]

end

section
variable [Fintype ι] [Finite κ] (s : C.Stack ι) (t : C.Stack κ)

theorem pr_mat_apply (hM : ∀ i j, M i j :ₒ s.part j ⟶ t.part i) (i : κ) (x : C.El) :
    t.pr i (s.mat t M x) = ∑ j, M i j (s.pr j x) := by
  rw [← comp_apply, pr_mat, desc_apply s (hM i)]

theorem pr_mat_pack (hM : ∀ i j, M i j :ₒ s.part j ⟶ t.part i) (i : κ) (x : ι → C.El) :
    t.pr i (s.mat t M (s.pack x)) = ∑ j, M i j (x j) := by
  rw [← comp_apply, pr_mat, desc_pack s (hM i)]

end

/-! Additivity -/

variable [Finite ι] (s : C.Stack ι) {f g : ι → C.Arr}

/- Arbitrary block types OK for additivity as long as matching entry types. -/

section
variable (X : C.Ob)

theorem lift_add (hp : ∀ i, (f i).Par (g i)) :
    s.lift X (fun i => f i + g i) = s.lift X f + s.lift X g := by
  unfold lift
  rw [← sumAll_add]
  · exact sumAll_congr _ _ fun i => by rw [comp_add _ (hp i)]
  · exact fun i => by wt

theorem lift_neg (f : ι → C.Arr) :
    s.lift X (fun i => -f i) = -s.lift X f := by simp [lift, sumAll_neg]

theorem lift_sub (hp : ∀ i, (f i).Par (g i)) :
    s.lift X (fun i => f i - g i) = s.lift X f - s.lift X g := by
  change s.lift X (fun i => f i + -g i) = _
  rw [lift_add, lift_neg]
  · rfl
  · exact hp

theorem lift_zero :
    s.lift X (fun i => (X).zero (s.part i)) =
      X.zero s.total := by
  unfold lift
  exact sumAll_zero (fun i => by simp)

end

section
variable (X : C.Ob)

theorem desc_add (hp : ∀ i, (f i).Par (g i)) :
    s.desc X (fun i => f i + g i) = s.desc X f + s.desc X g := by
  unfold desc
  rw [← sumAll_add]
  · exact sumAll_congr _ _ fun i => by rw [add_comp (hp i) _]
  · exact fun i => by wt

theorem desc_neg (f : ι → C.Arr) :
    s.desc X (fun i => -f i) = -s.desc X f := by simp [desc, sumAll_neg]

theorem desc_sub (hp : ∀ i, (f i).Par (g i)) :
    s.desc X (fun i => f i - g i) = s.desc X f - s.desc X g := by
  change s.desc X (fun i => f i + -g i) = _
  rw [desc_add, desc_neg]
  · rfl
  · exact hp

theorem desc_zero :
    s.desc X (fun i => (s.part i).zero (X)) =
      s.total.zero X := by
  unfold desc
  exact sumAll_zero (fun i => by simp)

end

section
variable (t : C.Stack ι)

theorem diag_add (hp : ∀ i, (f i).Par (g i)) :
    s.diag t (fun i => f i + g i) = s.diag t f + s.diag t g := by
  unfold diag
  rw [← sumAll_add]
  · exact sumAll_congr _ _ fun i => by rw [add_comp (hp i) _, comp_add _ (by wt)]
  · exact fun i => by wt

theorem diag_neg (f : ι → C.Arr) :
    s.diag t (fun i => -f i) = -s.diag t f := by simp [diag, sumAll_neg]

theorem diag_sub (hp : ∀ i, (f i).Par (g i)) :
    s.diag t (fun i => f i - g i) = s.diag t f - s.diag t g := by
  change s.diag t (fun i => f i + -g i) = _
  rw [diag_add, diag_neg]
  · rfl
  · exact hp

theorem diag_zero :
    s.diag t (fun i => (s.part i).zero (t.part i)) =
      s.total.zero t.total := by
  unfold diag
  exact sumAll_zero (fun i => by simp)

end

variable [Finite κ] (t : C.Stack κ) {N : κ → ι → C.Arr}

theorem mat_add (hp : ∀ i j, (M i j).Par (N i j)) :
    s.mat t (fun i j => M i j + N i j) = s.mat t M + s.mat t N := by
  simp only [mat_eq_lift, desc_add s _ (hp _)]
  rw [lift_add]
  exact fun _ => by wt

theorem mat_neg (M : κ → ι → C.Arr) :
    s.mat t (fun i j => -M i j) = -s.mat t M := by
  simp only [mat_eq_lift, desc_neg, lift_neg]

theorem mat_sub (hp : ∀ i j, (M i j).Par (N i j)) :
    s.mat t (fun i j => M i j - N i j) = s.mat t M - s.mat t N := by
  simp only [mat_eq_lift, desc_sub s _ (hp _)]
  rw [lift_sub]
  exact fun _ => by wt

theorem mat_zero :
    s.mat t (fun i j => (s.part j).zero (t.part i)) = s.total.zero t.total := by
  simp only [mat_eq_lift, desc_zero, lift_zero]

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet

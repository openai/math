module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Weight arrays
The collision argument uses positive weights on **rows** (labelled by ℕ).
We will take disjoint unions and subarrays, permute rows and scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Collision

/-- Finite array of positive weights, extended with zeros. -/
structure Weights where
  rows : Finset ℕ
  wt : ℕ → ℝ
  pos : ∀ {a}, a ∈ rows → 0 < wt a
  off : ∀ {a}, a ∉ rows → wt a = 0

namespace Weights

variable {c d e : Weights} {a : ℕ} {s t : ℝ}

lemma wt_nonneg (c : Weights) (a) : 0 ≤ c.wt a :=
  if h : a ∈ c.rows then (c.pos h).le else (c.off h).ge

lemma mem_iff : a ∈ c.rows ↔ 0 < c.wt a :=
  ⟨c.pos, fun h => by_contra fun k => h.ne' (c.off k)⟩

@[ext]
lemma ext (h : ∀ a, c.wt a = d.wt a) : c = d := by
  have e : c.rows = d.rows := Finset.ext fun a => by rw [mem_iff,mem_iff,h a]
  have f := funext h
  cases c; cases d; congr

instance : Zero Weights where
  zero := ⟨∅, fun _ => 0, fun h => (Finset.notMem_empty _ h).elim, fun _ => rfl⟩

@[simp] lemma rows_zero : (0 : Weights).rows = ∅ := rfl
@[simp] lemma wt_zero (a) : (0 : Weights).wt a = 0 := rfl

lemma eq_zero (h : c.rows = ∅) : c = 0 :=
  ext fun _ => c.off (by simp [h])

instance : Add Weights where
  add c d := {
    rows := c.rows ∪ d.rows
    wt := fun a => c.wt a + d.wt a
    pos := fun h => (Finset.mem_union.mp h).elim
      (fun k => add_pos_of_pos_of_nonneg (c.pos k) (d.wt_nonneg _))
      (fun k => add_pos_of_nonneg_of_pos (c.wt_nonneg _) (d.pos k))
    off := fun h => by
      obtain ⟨l,r⟩ := Finset.notMem_union.mp h
      rw [c.off l, d.off r, add_zero]
  }

@[simp] lemma rows_add : (c+d).rows = c.rows ∪ d.rows := rfl
@[simp] lemma wt_add (a) : (c+d).wt a = c.wt a + d.wt a := rfl

instance : AddCommMonoid Weights where
  add_comm _ _ := ext fun _ => add_comm ..
  add_assoc _ _ _ := ext fun _ => add_assoc ..
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  nsmul := nsmulRec

/-- Subarray, retaining full weights. -/
structure Part (c d : Weights) : Prop where
  agree : ∀ {a}, a ∈ c.rows → d.wt a = c.wt a

lemma Part.rows (h : c.Part d) : c.rows ⊆ d.rows :=
  fun _ ha => mem_iff.mpr ((c.pos ha).trans_eq (h.agree ha).symm)

@[refl] lemma Part.refl (c : Weights) : c.Part c := ⟨fun _ => rfl⟩

lemma Part.trans (h : c.Part d) (k : d.Part e) : c.Part e :=
  ⟨fun ha => (k.agree (h.rows ha)).trans (h.agree ha)⟩

/-- Row-disjoint. -/
def Sep (c d : Weights) : Prop := Disjoint c.rows d.rows

lemma Sep.rows (h : Sep c d) : Disjoint c.rows d.rows := h

@[symm] lemma Sep.symm (h : Sep c d) : Sep d c := h.rows.symm

lemma Sep.sub (h : Sep c d) (k : e.Part c) : Sep e d :=
  h.rows.mono_left k.rows

lemma Sep.left (h : Sep c d) : c.Part (c+d) :=
  ⟨fun ha => by rw [wt_add, d.off (Finset.disjoint_left.mp h ha), add_zero]⟩

lemma Sep.right (h : Sep c d) : d.Part (c+d) := by rw [add_comm]; exact h.symm.left

lemma Sep.add (h : Sep c e) (k : Sep d e) : Sep (c+d) e :=
  Finset.disjoint_union_left.mpr ⟨h,k⟩

lemma Part.exists_sep_add (h : c.Part d) : ∃ e, c.Sep e ∧ d = c+e := by
  let e : Weights := {
    rows := d.rows \ c.rows
    wt := fun a => if a ∈ c.rows then 0 else d.wt a
    pos := fun ha => by
      obtain ⟨l,r⟩ := Finset.mem_sdiff.mp ha
      rw [ite_eq_right r]
      exact d.pos l
    off := fun ha => by
      split
      · rfl
      · rename_i k
        exact d.off (fun l => ha (Finset.mem_sdiff.mpr ⟨l,k⟩))
  }
  refine ⟨e, Finset.disjoint_sdiff, ext fun a => ?_⟩
  by_cases k : a ∈ c.rows
  · simp [e, k, h.agree k]
  · simp [e, k, c.off k]

/-- A single row array (use with positive weight). -/
def oneRow (a : ℕ) (t : ℝ) : Weights where
  rows := {a}
  wt b := if b = a then (if 0 < t then t else 1) else 0
  pos := by
    simp only [Finset.mem_singleton, forall_eq, ↓reduceIte]
    split <;> simp_all
  off := fun h => ite_eq_right (Finset.notMem_singleton.mp h)

@[simp] lemma rows_oneRow : (oneRow a t).rows = {a} := rfl

lemma wt_oneRow (ht : 0 < t) : (oneRow a t).wt a = t := by
  simp [oneRow, ht]

lemma one_part (ha : a ∈ c.rows) : (oneRow a (c.wt a)).Part c := by
  constructor
  intro b hb
  obtain rfl := Finset.mem_singleton.mp hb
  exact (wt_oneRow (c.pos ha)).symm

@[elab_as_elim, induction_eliminator]
lemma induction {p : Weights → Prop} (c : Weights)
    (zero : p 0)
    (one : ∀ a t, 0 < t → p (oneRow a t))
    (add : ∀ d e, d.Sep e → p d → p e → p (d+e)) : p c := by
  induction h : c.rows.card using Nat.strong_induction_on generalizing c with
  | h _ ih =>
    rcases Finset.eq_empty_or_nonempty c.rows with z|⟨a,ha⟩
    · exact (eq_zero z).symm ▸ zero
    obtain ⟨e,hsep,ec⟩ := (one_part ha).exists_sep_add
    rw [ec] at h ⊢
    apply add _ _ hsep (one _ _ (c.pos ha))
    rw [rows_add, Finset.card_union_of_disjoint hsep, rows_oneRow, Finset.card_singleton] at h
    exact ih _ (by omega) _ rfl

def budget (c : Weights) : ℝ := ∑ a ∈ c.rows, (c.wt a)^2

lemma budget_nonneg (c : Weights) : 0 ≤ c.budget :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma wt_sq_le (h : a ∈ c.rows) : c.wt a ^ 2 ≤ c.budget :=
  Finset.single_le_sum (f := fun i => c.wt i ^ 2) (fun _ _ => sq_nonneg _) h

lemma budget_pos (h : c ≠ 0) : 0 < c.budget := by
  obtain ⟨_,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt eq_zero h)
  exact (pow_pos (c.pos ha) _).trans_le (wt_sq_le ha)

@[simp] lemma budget_zero : budget 0 = 0 := Finset.sum_empty

lemma budget_oneRow (ht : 0 < t) : (oneRow a t).budget = t^2 := by
  simp [budget, wt_oneRow ht]

lemma Sep.sum (h : Sep c d) (f : ℕ → ℝ → ℝ) :
    ∑ a ∈ (c+d).rows, f a ((c+d).wt a) =
    (∑ a ∈ c.rows, f a (c.wt a)) + ∑ a ∈ d.rows, f a (d.wt a) := by
  rw [rows_add, Finset.sum_union h.rows]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun a ha => congrArg (f a) (h.left.agree ha))
    (Finset.sum_congr rfl fun a ha => congrArg (f a) (h.right.agree ha))

lemma Sep.budget (h : Sep c d) : (c+d).budget = c.budget + d.budget :=
  h.sum (fun _ w => w^2)

def Small (c : Weights) (t : ℝ) : Prop := ∀ a ∈ c.rows, c.wt a ≤ t

lemma Small.part (h : d.Small t) (k : c.Part d) : c.Small t :=
  fun _ ha => (k.agree ha).symm.trans_le (h _ (k.rows ha))

lemma small_zero : Small 0 t := fun _ ha => (Finset.notMem_empty _ ha).elim

lemma Sep.small (h : Sep c d) (hc : c.Small t) (hd : d.Small t) : (c+d).Small t :=
  fun _ ha => (Finset.mem_union.mp ha).elim
    (fun l => (h.left.agree l).trans_le (hc _ l))
    (fun l => (h.right.agree l).trans_le (hd _ l))

/-- Scale weights by a positive real. -/
def scale (c : Weights) (t : ℝ) : Weights where
  rows := c.rows
  wt a := (if 0 < t then t else 1) * c.wt a
  pos := fun h => mul_pos (by split <;> simp_all) (c.pos h)
  off := fun h => by rw [c.off h, mul_zero]

@[simp] lemma rows_scale : (c.scale t).rows = c.rows := rfl

lemma wt_scale (ht : 0 < t) (a) : (c.scale t).wt a = t * c.wt a := by simp [scale,ht]

@[simp] lemma scale_one (c : Weights) : c.scale 1 = c :=
  ext fun _ => by rw [wt_scale one_pos, one_mul]

lemma scale_scale (hs : 0 < s) (ht : 0 < t) : (c.scale t).scale s = c.scale (s*t) :=
  ext fun _ => by rw [wt_scale hs,wt_scale ht,wt_scale (mul_pos hs ht),mul_assoc]

lemma scale_inv (ht : 0 < t) : (c.scale t).scale t⁻¹ = c := by
  rw [scale_scale (inv_pos.mpr ht) ht, inv_mul_cancel₀ ht.ne', scale_one]

lemma inv_scale (ht : 0 < t) : (c.scale t⁻¹).scale t = c := by
  simpa using scale_inv (c := c) (inv_pos.mpr ht)

lemma Part.scale (h : c.Part d) (t : ℝ) : (c.scale t).Part (d.scale t) :=
  ⟨fun ha => congrArg (_ * ·) (h.agree ha)⟩

lemma Sep.scale (h : c.Sep d) (t : ℝ) : (c.scale t).Sep (d.scale t) := h

@[simp] lemma zero_scale : scale 0 t = 0 := eq_zero rfl

lemma oneRow_scale (hs : 0 < s) (ht : 0 < t) :
    (oneRow a t).scale s = oneRow a (s*t) := by
  ext b
  by_cases h : b = a
  · rw [h, wt_scale hs, wt_oneRow ht, wt_oneRow (mul_pos hs ht)]
  simp [oneRow, scale, h]

lemma add_scale : (c+d).scale t = c.scale t + d.scale t :=
  ext fun _ => mul_add ..

lemma budget_scale (ht : 0 < t) (c : Weights) : (c.scale t).budget = t^2 * c.budget := by
  simp_rw [budget,rows_scale,wt_scale ht,mul_pow,Finset.mul_sum]

lemma small_scale (hc : c.budget = 1) (ht : 0 < t) (h : t ≤ s) : (c.scale t).Small s := by
  intro a ha
  have h' := wt_sq_le (c := c) ha
  rw [hc] at h'
  rw [wt_scale ht]
  exact (mul_le_of_le_one_right ht.le (by nlinarith)).trans h

/-- Permute rows. -/
def move (c : Weights) (π : Equiv.Perm ℕ) : Weights where
  rows := c.rows.image π
  wt a := c.wt (π.symm a)
  pos := fun h => c.pos (by obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h; simpa)
  off := fun h => c.off (fun k => h (Finset.mem_image.mpr ⟨_,k,π.apply_symm_apply _⟩))

variable {π : Equiv.Perm ℕ}

lemma rows_move : (c.move π).rows = c.rows.image π := rfl

lemma wt_move (a) : (c.move π).wt a = c.wt (π.symm a) := rfl

lemma mem_move : a ∈ (c.move π).rows ↔ π.symm a ∈ c.rows := by rw [mem_iff,mem_iff]; rfl

@[simp] lemma mem_move_apply : π a ∈ (c.move π).rows ↔ a ∈ c.rows := by
  rw [mem_move,π.symm_apply_apply]

@[simp] lemma wt_move_apply : (c.move π).wt (π a) = c.wt a := by rw [wt_move,π.symm_apply_apply]

@[simp] lemma move_symm : (c.move π).move π.symm = c := ext fun _ => wt_move_apply

@[simp] lemma symm_move : (c.move π.symm).move π = c := move_symm

@[simp] lemma zero_move : move 0 π = 0 := ext fun _ => rfl

@[simp] lemma oneRow_move : (oneRow a t).move π = oneRow (π a) t := by
  ext b
  simp [wt_move, oneRow, Equiv.symm_apply_eq]

lemma add_move : (c+d).move π = c.move π + d.move π := ext fun _ => rfl

lemma scale_move : (c.scale t).move π = (c.move π).scale t := rfl

@[simp] lemma budget_move : (c.move π).budget = c.budget := by
  simp [budget, rows_move, Finset.sum_image π.injective.injOn]

lemma Part.move (h : c.Part d) (π) : (c.move π).Part (d.move π) :=
  ⟨fun ha => h.agree (mem_move.mp ha)⟩

lemma Sep.move (h : c.Sep d) (π) : (c.move π).Sep (d.move π) :=
  Finset.disjoint_left.mpr fun _ l r => Finset.disjoint_left.mp h
    (mem_move.mp l) (mem_move.mp r)

lemma Small.move (h : c.Small t) (π) : (c.move π).Small t :=
  fun _ ha => h _ (mem_move.mp ha)

lemma move_eq (h : ∀ a ∈ c.rows, π a = a) : c.move π = c := by
  induction c with
  | zero => exact zero_move
  | one => rw [oneRow_move, h _ (Finset.mem_singleton_self _)]
  | add d e k ih jh => rw [add_move, ih (fun _ ha => h _ (k.left.rows ha)),
      jh (fun _ ha => h _ (k.right.rows ha))]

end Weights
end OAI.NumberTheory.BSD.C14.Collision

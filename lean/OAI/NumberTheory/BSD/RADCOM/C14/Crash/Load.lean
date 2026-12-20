module

public import OAI.NumberTheory.ShaFiniteness.Base

/-!
# Finite positive weight arrays
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Crash

structure Load where
  s : Finset ℕ
  w : ℕ → ℝ
  pos {j} : j ∈ s → 0 < w j
  null {j} : j ∉ s → w j = 0

namespace Load

variable {c d e : Load} {j : ℕ}

theorem nonneg (c : Load) (j) : 0 ≤ c.w j :=
  if h : j ∈ c.s then (c.pos h).le else (c.null h).ge

theorem mem : j ∈ c.s ↔ 0 < c.w j :=
  ⟨c.pos, fun h => by_contra fun hn => h.ne' (c.null hn)⟩

@[ext] theorem ext (h : ∀ j, c.w j = d.w j) : c = d := by
  have hs : c.s = d.s := Finset.ext fun j => by rw [mem, mem, h]
  have hw := funext h
  cases c; cases d
  cases hs; cases hw; rfl

instance : Zero Load := ⟨⟨∅, fun _ => 0, by simp, by simp⟩⟩

@[simp] theorem zero_s : (0 : Load).s = ∅ := rfl
@[simp] theorem zero_w (j) : (0 : Load).w j = 0 := rfl

instance : Add Load where
  add c d := {
    s := c.s ∪ d.s
    w := fun j => c.w j + d.w j
    pos := fun h => (Finset.mem_union.mp h).elim
      (fun hj => add_pos_of_pos_of_nonneg (c.pos hj) (d.nonneg _))
      (fun hj => add_pos_of_nonneg_of_pos (c.nonneg _) (d.pos hj))

    null := by
      intro j h
      rw [Finset.mem_union, not_or] at h
      rw [c.null h.1, d.null h.2, add_zero] }

@[simp] theorem add_s (c d : Load) : (c+d).s = c.s ∪ d.s := rfl
@[simp] theorem add_w (c d : Load) (j) : (c+d).w j = c.w j + d.w j := rfl

instance : AddCommMonoid Load where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  add_comm _ _ := by ext; simp [add_comm]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec

def scale (c : Load) (t : ℝ) : Load :=
  { s := c.s
    w := if 0 < t then fun j => t * c.w j else c.w
    pos := by
      split
      · exact fun hj => mul_pos (by assumption) (c.pos hj)
      · exact fun hj => c.pos hj
    null := by
      split <;> intro j hj <;> simp [c.null hj] }

@[simp] theorem scale_s (c : Load) (t) : (c.scale t).s = c.s := rfl
@[simp] theorem scale_w (c : Load) {t} (ht : 0 < t) (j) :
    (c.scale t).w j = t * c.w j := by simp [scale, ht]

def perm (c : Load) (π : Equiv.Perm ℕ) : Load where
  s := c.s.map π.toEmbedding
  w j := c.w (π.symm j)
  pos := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    simpa using c.pos hi
  null hj := c.null fun hi => hj (Finset.mem_map.mpr ⟨_,hi,π.apply_symm_apply _⟩)

@[simp] theorem perm_s (c : Load) (π) : (c.perm π).s = c.s.map π.toEmbedding := rfl
@[simp] theorem perm_w (c : Load) (π) (j) : (c.perm π).w j = c.w (π.symm j) := rfl

/-- Subarray. -/
structure Sub (c d : Load) : Prop where
  subset : c.s ⊆ d.s
  eq {j : ℕ} : j ∈ c.s → c.w j = d.w j

theorem Sub.refl (c : Load) : c.Sub c := ⟨by rfl, fun _ => rfl⟩
theorem Sub.trans (h : c.Sub d) (k : d.Sub e) : c.Sub e :=
  ⟨fun _ hi => k.subset (h.subset hi),
    fun hi => (h.eq hi).trans (k.eq (h.subset hi))⟩

theorem Sub.left (h : Disjoint c.s d.s) : c.Sub (c+d) where
  subset := Finset.subset_union_left
  eq hi := by rw [add_w, d.null (Finset.disjoint_left.mp h hi), add_zero]

theorem Sub.right (h : Disjoint c.s d.s) : d.Sub (c+d) :=
  add_comm d c ▸ Sub.left h.symm

def v (c : Load) : ℝ := ∑ j ∈ c.s, c.w j ^ 2

theorem v_nonneg (c : Load) : 0 ≤ c.v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem v_pos (h : c.s.Nonempty) : 0 < c.v :=
  Finset.sum_pos (fun _ hj => pow_pos (c.pos hj) _) h

@[simp] theorem v_zero : (0 : Load).v = 0 := by simp [v]
@[simp] theorem v_perm (c : Load) (π) : (c.perm π).v = c.v := by simp [v]

@[simp] theorem v_scale (c : Load) {t} (ht : 0 < t) :
    (c.scale t).v = t^2 * c.v := by simp [v, ht, mul_pow, Finset.mul_sum]

theorem v_add (h : Disjoint c.s d.s) : (c+d).v = c.v + d.v := by
  unfold v
  rw [add_s, Finset.sum_union h]
  congr 1
  · exact Finset.sum_congr rfl fun _ hi => congrArg (· ^ 2) ((Sub.left h).eq hi).symm
  · exact Finset.sum_congr rfl fun _ hi => congrArg (· ^ 2) ((Sub.right h).eq hi).symm

theorem w_sq (c : Load) (j) : c.w j ^ 2 ≤ c.v := by
  by_cases hj : j ∈ c.s
  · exact Finset.single_le_sum (f := fun i => c.w i ^ 2) (fun _ _ => sq_nonneg _) hj
  · simpa [c.null hj] using v_nonneg c

def unit : Load where
  s := {0}
  w j := if j = 0 then 1 else 0
  pos := by simp
  null := by simp

@[simp] theorem unit_v : unit.v = 1 := by simp [v, unit]

end Load
end OAI.NumberTheory.BSD.RADCOM.C14.Crash

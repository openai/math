module
public import OAI.NumberTheory.RankCircuits.Ramp.Grid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf

set_option synthInstance.maxSize 4096

/-- Mesh multiples. -/
@[internal] def Locked (x : ℝˢ) := ∃ i : ℤˢ, x = i * mesh

namespace Locked

variable {x y : ℝˢ}

theorem zero : Locked 0 :=
  ⟨0,by standardize; simp⟩

theorem one : Locked mesh :=
  ⟨1,by standardize; simp⟩

theorem add (a : Locked x) (b : Locked y) : Locked (x+y) := by
  obtain ⟨i,rfl⟩ := a; obtain ⟨j,rfl⟩ := b
  exact ⟨i+j,by standardize; simp [add_mul]⟩

theorem neg (a : Locked x) : Locked (-x) := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨-i,by standardize; simp⟩

theorem sub (a : Locked x) (b : Locked y) : Locked (x-y) :=
  by rw [sub_eq_add_neg]; exact add a b.neg

theorem nat (n : ℕˢ) : Locked (n * mesh) :=
  ⟨(n:ℤˢ), by standardize; simp⟩

theorem ticks (n : ℕˢ) : Locked (tick n) := nat n

theorem ticks_reach : Locked reach := ticks count

end Locked

/-- Truncate toward zero. -/
@[internal] def notate (x : ℝˢ) : ℝˢ :=
  if 0 ≤ x then hnfloor (x/mesh) * mesh
  else -(hnfloor (-x/mesh) * mesh)

theorem notate_neg (x : ℝˢ) : notate (-x) = -notate x := by
  unfold notate
  standardize
  split_ifs
  · simp [show x = 0 by linarith]
  · simp
  · simp
  · linarith

theorem locked_notate (x) : Locked (notate x) := by
  unfold notate; split
  · exact .nat _
  exact .neg (.nat _)

@[trop_trigger notate] theorem notate_error (x : ℝˢ) :
    |notate x - x| < mesh ∧ |notate x| ≤ |x| := by
  have k (z : ℝˢ) (p : 0 ≤ z) :
      let u : ℝˢ := hnfloor (z/mesh) * mesh
      0 ≤ u ∧ u ≤ z ∧ z < u+mesh := by
    exact ⟨by cash [mesh_pos],by cash [mesh_pos],by cash [mesh_pos]⟩
  dsimp only at k
  unfold notate; split
  · constructor <;> cash [k x (by assumption)]
  · constructor <;> cash [k (-x) (by cash)]

theorem Locked.notate {x} (a : Locked x) : notate x = x := by
  have h := notate_error x
  obtain ⟨i,e⟩ := (locked_notate x).sub a
  have : |(i:ℝˢ)| < 1 := by cash [mesh_pos]
  have z : (i:ℝˢ) = 0 := by standardize with this; norm_cast at *; rw [abs_lt] at this; omega
  cash

theorem notate_pick {x : ℝˢ} (p : 0 ≤ x) (b : x ≤ reach) :
    notate x = tick (hval (pickTick x)) := by
  rw [notate,ite_eq_left p,(pick_eq p b).2.2.2]; rfl

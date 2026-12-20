module

public import OAI.NumberTheory.EllipticRank.Geo.Population

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

namespace Hue

instance : Nonempty Hue := ⟨red⟩

def tag : Hue → Tag
  | red => 2
  | blue => 3
  | mark => 4
  | fog => 5

theorem inj : Function.Injective tag := by intro a b; cases a <;> cases b <;> decide

theorem ne_zero (i) : tag i ≠ 0 := by cases i <;> decide
theorem ne_one (i) : tag i ≠ 1 := by cases i <;> decide

theorem cases_tag (j : Tag) : j = 0 ∨ j = 1 ∨ ∃ i, tag i = j := by
  revert j
  decide

def stripe (i : Hue) : Tags := fun j => if j = i.tag then 1 else 0

@[simp] theorem stripe_self (i) : stripe i (tag i) = 1 := ite_eq_left rfl
@[simp] theorem stripe_zero (i) : stripe i 0 = 0 := ite_eq_right (ne_zero i).symm

end Hue

namespace Layer

/-- Hub tags including layer parity. -/
def paint (j : Layer p) : Tags :=
  fun i => if i = Hue.red.tag then (j.val % 2 : ℕ) else 0

@[simp] theorem paint_zero (j : Layer p) : j.paint 0 = 0 :=
  ite_eq_right Hue.red.ne_zero.symm

@[simp] theorem paint_one (j : Layer p) : j.paint 1 = 0 :=
  ite_eq_right Hue.red.ne_one.symm

theorem paint_bound (j : Layer p) (i) : |j.paint i| ≤ p.e.d := by
  have : j.val % 2 ≤ 1 := by omega
  unfold paint; split
  · exact (show _ ≤ (1:ℝ) by rw [abs_of_nonneg (by positivity)]; exact_mod_cast this).trans
      (by grows)
  · simp

theorem paint_next (j : Layer p) (h) : |(j.next h).paint Hue.red.tag - j.paint Hue.red.tag| = 1 := by
  rw [paint,paint,ite_eq_left rfl,ite_eq_left rfl]
  have : (j.next h).val = j.val + 1 := rfl
  have z : ((j.next h).val % 2 : ℕ) = 0 ∧ j.val%2 = 1 ∨
      ((j.next h).val % 2 : ℕ) = 1 ∧ j.val%2 = 0 := by omega
  rcases z with ⟨h,g⟩|⟨h,g⟩ <;> rw [h,g] <;> norm_num

end Layer

namespace Shape

variable (s : Shape p)

/-- Stage tags including counts. -/
def paint : Tags := fun j =>
  if j=0 then 0 else if j=1 then 1 else s.n (Function.invFun Hue.tag j)

@[simp] theorem paint_zero : s.paint 0 = 0 := ite_eq_left rfl

@[simp] theorem paint_one : s.paint 1 = 1 := by simp [paint]

@[simp] theorem paint_tag (i : Hue) : s.paint i.tag = s.n i := by
  rw [paint,ite_eq_right i.ne_zero,ite_eq_right i.ne_one,Function.leftInverse_invFun Hue.inj]

theorem paint_bound (i) : |s.paint i| ≤ p.e.d := by
  unfold paint; split_ifs <;> grows

end Shape

theorem Step.paint (f : Step p) : f.t.paint = f.s.paint + f.i.stripe := by
  funext j
  rw [Pi.add_apply]
  rcases Hue.cases_tag j with rfl|rfl|⟨k,rfl⟩
  · simp
  · simp [Hue.stripe,f.i.ne_one.symm]
  · rw [Shape.paint_tag,Shape.paint_tag]
    by_cases e : k = f.i
    · subst k
      have : f.t.n f.i = f.s.n f.i + 1 := f.r.dst_bit
      simp [this]
    rw [Hue.stripe,ite_eq_right (fun eq => e (Hue.inj eq)),add_zero]
    exact congrArg Nat.cast (f.s.push_off _ _ _ e)

end OAI.NumberTheory.EllipticRank.Geo

module

public import OAI.NumberTheory.EllipticRank.Inv.Contract

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open scoped BigOperators

/-- Mix two points. -/
structure Blend where
  a : ℝ
  b : ℝ
  left : 0 ≤ a
  right : 0 ≤ b
  sum : a + b = 1

namespace Blend

variable (m : Blend) {X : Type*} [AddCommMonoid X] [Module ℝ X]

@[implicit_reducible] def of (x y : X) : X := m.a • x + m.b • y

theorem mem {s : Set X} {x y : X} (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) :
    m.of x y ∈ s :=
  hs hx hy m.left m.right m.sum

omit m in
theorem convex (p : X → Prop) (c : ∀ (m : Blend) {x y}, p x → p y → p (m.of x y)) :
    Convex ℝ {x | p x} :=
  fun _ hx _ hy _ _ a b e => c ⟨_,_,a,b,e⟩ hx hy

/-- Predicate that z blends x,y; `do_blend` tactic for affine expressions. -/
def Mix (x y z : ℝ) : Prop := z = m.a * x + m.b * y

variable {x y z u v w : ℝ}

theorem eq (hx : x = u) (hy : y = v) (h : m.Mix x y z) (g : m.Mix u v w) :
    z = w := by
  rw [h,g,hx,hy]

theorem le (hx : x ≤ u) (hy : y ≤ v) (h : m.Mix x y z) (g : m.Mix u v w) :
    z ≤ w := by
  rw [h,g]
  exact add_le_add (mul_le_mul_of_nonneg_left hx m.left) (mul_le_mul_of_nonneg_left hy m.right)

variable {m}

theorem const (x : ℝ) : m.Mix x x x := by
  rw [Mix, ← add_mul,m.sum,one_mul]

theorem val {x y : ℝ} : m.Mix x y (m.a * x + m.b * y) := rfl

theorem neg (h : m.Mix x y z) : m.Mix (-x) (-y) (-z) := by
  rw [h,Mix]; ring

theorem add (h : m.Mix x y z) (g : m.Mix u v w) :
    m.Mix (x + u) (y + v) (z + w) := by
  rw [h,g,Mix]; ring

theorem sub (h : m.Mix x y z) (g : m.Mix u v w) :
    m.Mix (x - u) (y - v) (z - w) := by
  rw [h,g,Mix]; ring

theorem mul (h : m.Mix x y z) :
    m.Mix (u * x) (u * y) (u * z) := by
  rw [h,Mix]; ring

theorem div (h : m.Mix x y z) :
    m.Mix (x / u) (y / u) (z / u) := by
  rw [h,Mix]; ring

theorem total {ι : Type*} [Fintype ι] {f g h : ι → ℝ} (hyp : ∀ i, m.Mix (f i) (g i) (h i)) :
    m.Mix (∑ i, f i) (∑ i, g i) (∑ i, h i) := by
  rw [Mix,Finset.mul_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => hyp i)

theorem avg {ι : Type*} [Fintype ι] {f g h : ι → ℝ} (hyp : ∀ i, m.Mix (f i) (g i) (h i)) :
    m.Mix (𝔼 i, f i) (𝔼 i, g i) (𝔼 i, h i) := by
  rw [Mix,Finset.mul_expect,Finset.mul_expect, ← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl (fun i _ => hyp i)

variable (m)

theorem abs (hx : |x| ≤ u) (hy : |y| ≤ v) (h : m.Mix x y z) (g : m.Mix u v w) :
    |z| ≤ w :=
  abs_le.mpr ⟨m.le (abs_le.mp hx).1 (abs_le.mp hy).1 (neg g) h,
    m.le (abs_le.mp hx).2 (abs_le.mp hy).2 h g⟩

macro "do_blend" : tactic =>
  `(tactic| with_reducible_and_instances
      repeat' first
        | apply const | apply val | apply add | apply sub | apply mul
        | apply div | apply neg | apply total | apply avg | intro)

end Blend

end OAI.NumberTheory.EllipticRank.Inv.Palette

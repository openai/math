module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Upper estimates at variable scale
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Filter Topology


variable {α : Type} {l : Filter α} {m m' x y : α → ℝ}

/-- Upper bound o(m), used with m nonnegative and x a rank error. -/
def Tiny (l : Filter α) (m x : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, x t ≤ ε * m t

theorem Tiny.mono (hy : Tiny l m y) (h : ∀ t, x t ≤ y t) : Tiny l m x :=
  fun e he => (hy e he).mono fun t ht => (h t).trans ht

theorem Tiny.add (hx : Tiny l m x) (hy : Tiny l m y) :
    Tiny l m (fun t => x t + y t) := by
  intro ε h
  filter_upwards [hx _ (half_pos h),hy _ (half_pos h)] with t a b
  simpa only [← add_mul, add_halves] using add_le_add a b

theorem tiny_zero (hm : ∀ t, 0 ≤ m t) : Tiny l m (fun _ => 0) :=
  fun _ h => .of_forall fun t => mul_nonneg h.le (hm t)

theorem Tiny.mul_right (hx : Tiny l m x) (hm' : ∀ t, 0 ≤ m' t) :
    Tiny l (fun t => m t * m' t) (fun t => x t * m' t) := by
  intro ε h
  filter_upwards [hx ε h] with t a
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right a (hm' _)

theorem Tiny.mul_left (hx : Tiny l m x) (hm' : ∀ t, 0 ≤ m' t) :
    Tiny l (fun t => m' t * m t) (fun t => m' t * x t) := by
  simpa only [mul_comm (m' _)] using hx.mul_right hm'

theorem Tiny.mul_const (hx : Tiny l m x) {c : ℝ} (hc : 0 ≤ c) (hm : ∀ t, 0 ≤ m t) :
    Tiny l m (fun t => x t * c) := by
  rcases hc.eq_or_lt with rfl|hc
  · simpa only [mul_zero] using tiny_zero (l:=l) hm
  intro ε h
  filter_upwards [hx _ (div_pos h hc)] with t a
  exact (le_div_iff₀ hc).mp (by rwa [mul_div_right_comm])

theorem tiny_of_tendsto (hm : ∀ᶠ t in l, 0 < m t)
    (h : Tendsto (fun t => x t / m t) l (𝓝 0)) : Tiny l m x := by
  intro ε he
  filter_upwards [hm,h.eventually (ge_mem_nhds he)] with t pos ht
  exact (div_le_iff₀ pos).mp ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

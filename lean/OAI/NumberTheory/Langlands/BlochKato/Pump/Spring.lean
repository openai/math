module

public import OAI.NumberTheory.Langlands.Concave.Moreau
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Finding finite pressure solutions

A convenient approximate stationarity in a CAT(0) space (for
`sr:th:11:pressure`, Paper 9). Let J be the cost sought to be minimized.
At every eligible point x we have, up to constants, a surrogate

    J(y) ≈ −f(y) + ‖y‖²/2

where f is closed concave; the error is bounded by strictly less than
half squared distance to x. It suffices to ask for a nearly-best bounded
eligible cost. Then x is nearly stationary for its **own** f. The method
needs f's objective approximable up to its supremum on eligible points,
but doesn't require exact minimizers for the cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

variable {X : Type*} [PseudoMetricSpace X] [Zero X]
  {f g : Concave X} {x y : X} {ε δ : ℝ}

/-- Slack to maximum, with quadratic penalty at 0. -/
def slack (f : Concave X) (x : X) : ℝ :=
  f.M 1 0 - f x + dist 0 x ^ 2 / 2

/-- Nearly stationary. -/
structure Root (f : Concave X) (x : X) (ε : ℝ) : Prop where
  mem : x ∈ f.dom
  le : slack f x ≤ ε

theorem Root.test (hx : x ∈ f.dom) (h : ∀ z ∈ f.dom,
    f z - dist 0 z ^ 2 / 2 ≤ f x - dist 0 x ^ 2 / 2 + ε) :
    Root f x ε := by
  have hM : f.M 1 0 ≤ _ := f.M_le (fun z hz => by simpa using h z hz)
  exact ⟨hx, by unfold slack; linarith⟩

theorem Root.mono (hx : Root f x ε) (h : ε ≤ δ) : Root f x δ :=
  ⟨hx.mem,hx.le.trans h⟩

variable [CAT0 X] [CompleteSpace X]

theorem sq_le_slack (hx : x ∈ f.dom) :
    dist (f.prox 1 0) x ^ 2 ≤ 2 * slack f x := by
  unfold slack
  linear_combination 2 * f.gap one_pos 0 hx

theorem slack_nonneg (hx : x ∈ f.dom) : 0 ≤ slack f x := by
  linarith [sq_le_slack hx, sq_nonneg (dist (f.prox 1 0) x)]

theorem Root.nonneg (hx : Root f x ε) : 0 ≤ ε :=
  (slack_nonneg hx.mem).trans hx.le

theorem Root.bound (hx : Root f x ε) (hy : y ∈ f.dom) :
    f y - dist 0 y ^ 2 / 2 ≤ f x - dist 0 x ^ 2 / 2 + ε := by
  have := sub_le_sub hx.le (slack_nonneg hy)
  unfold slack at this
  linarith

theorem Root.distance (hx : Root f x ε) :
    dist (f.prox 1 0) x ≤ √(2*ε) :=
  Real.le_sqrt_of_sq_le ((sq_le_slack hx.mem).trans (by linarith [hx.le]))

/-- Weighted two-gap bound with one point closer to the maximum than the other. -/
private theorem pair (hx : x ∈ f.dom) (hy : y ∈ f.dom)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    (1 - δ) * dist x y ^ 2 / 2 ≤ slack f y + slack f x / δ := by
  let a := dist (f.prox 1 0) x
  let b := dist (f.prox 1 0) y
  have t : dist x y ≤ a + b := dist_triangle_left ..
  have s : dist x y ^ 2 ≤ (a+b)^2 := by gcongr

  rw [← sub_le_iff_le_add', le_div_iff₀ hd]
  have hn := sub_nonneg.mpr hd'
  linear_combination
    (δ * (1 - δ)) * s / 2 + sq_le_slack hx / 2 + δ * sq_le_slack hy / 2 +
    sq_nonneg (δ*b - (1-δ)*a) / 2 + δ * sq_nonneg a / 2

/-- Cost gap to one competitor, if the surrogate minorizes predicted
improvement up to the quadratic discount. -/
theorem Root.gap (hx : Root f x ε) (hy : y ∈ f.dom) {Jx Jy : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (near : Jx - Jy ≤
      (f y - dist 0 y ^ 2 / 2) - (f x - dist 0 x ^ 2 / 2) +
      (1 - δ) * dist x y ^ 2 / 2) :
    δ * dist x y ^ 2 / 4 ≤ Jy - Jx + 3 * ε / δ := by
  have n := hx.nonneg
  have h := pair hx.mem hy (half_pos hd) (by linarith)
  have h₀ : slack f x + slack f x / (δ / 2) ≤ 3 * ε / δ := by
    field_simp
    nlinarith [hx.le]
  unfold slack at h h₀
  linarith

/-- Converse. If eligible points recover the supremum of the surrogate,
a nearly-best cost gives a stationary point. -/
theorem Root.from_low (hx : x ∈ f.dom) (hd : 0 < δ) (hd' : δ ≤ 1)
    (recover : ∀ e : ℝ, 0 < e → ∃ y, Root f y e ∧
      (f y - dist 0 y ^ 2 / 2) - (f x - dist 0 x ^ 2 / 2) ≤
        ε * δ / 2 + (1 - δ) * dist x y ^ 2 / 2) :
    Root f x ε := by
  refine ⟨hx, le_of_mul_le_mul_left ?_ (half_pos hd)⟩
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨y, r, near⟩ := recover (e * (δ / 2)) (by positivity)
  have h : slack f y + (1 - δ / 2) * (slack f y / (δ / 2)) ≤ e := by
    field_simp
    linarith [r.le]
  have n : 0 ≤ 1 - δ / 2 := by linarith
  have p := pair r.mem hx (half_pos hd) (by linarith)
  rw [dist_comm y] at p
  unfold slack at h p ⊢
  linear_combination near +
    (1 - δ/2) * p + h + sq_nonneg (δ * dist x y) / 8

/-- Lower bound paired against one's own surrogate. -/
theorem Root.lower (hx : Root f x ε) (ho : (0:X) ∈ f.dom) (hf : f 0 = 0) :
    dist 0 x ^ 2 - ε - √(2 * ε) * dist 0 x ≤ f x := by
  have d := dist_triangle 0 (f.prox 1 0) x
  have gap := f.gap one_pos 0 ho
  rw [hf, dist_self, dist_comm (f.prox 1 0)] at gap
  have h := hx.le
  unfold slack at h
  linear_combination gap + h + dist 0 x * d + dist 0 x * hx.distance +
    sq_nonneg (dist 0 (f.prox 1 0) - dist 0 x) / 2

/-- Passing to a new surrogate after adjoining a passive factor of norm D.
All in an ambient space large enough for both factors. -/
theorem Root.passive {D cost : ℝ} (hx : Root f x ε) (hy : y ∈ g.dom)
    (hD : 0 ≤ D) (hd : g.dom ⊆ f.dom)
    (grow : ∀ z ∈ g.dom, g z ≤ f z + D * dist x z)
    (total : g y - dist 0 y ^ 2 / 2 =
      f x - dist 0 x ^ 2 / 2 + D ^ 2 / 2 - cost) :
    Root g y (ε + D * √(2 * ε) + cost) := by
  refine Root.test hy fun z hz => ?_
  rw [total]
  have h := dist_triangle_left x z (f.prox 1 0)
  have p := hx.le
  unfold slack at p
  linear_combination grow z hz + D * h + D * hx.distance +
    f.gap one_pos 0 (hd hz) + p + sq_nonneg (dist (f.prox 1 0) z - D) / 2

theorem Root.strong (hx : Root f x ε) (hy : y ∈ f.dom) :
    dist x y ^ 2 / 2 ≤
      (f x - dist 0 x ^ 2 / 2) - (f y - dist 0 y ^ 2 / 2) +
      ε + √(2 * ε) * dist x y := by
  have d := dist_triangle_left x y (f.prox 1 0)
  have h := hx.le
  unfold slack at h
  linear_combination h + f.gap one_pos 0 hy + dist x y * hx.distance +
    dist x y * d + sq_nonneg (dist x y - dist (f.prox 1 0) y)/2

end OAI.NumberTheory.Langlands.BlochKato.Pump

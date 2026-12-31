module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.CrossingTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Cut

/-!
# Single crossing transfer for two offers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace CrossingTest

open Combinatorics.Langlands

open Splice

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {L : Label I}
variable {w : World I C H} {x y : Offer C H L} {a b : H × ℝ} {z r : ℝ}

lemma Blocked.shut (h : Blocked w x y a b z)
    (two : Crossing.TwoOrders.{0,0}) (small : Slack w.t L r)
    (hx : |x.rate| < r) :
    w.b.call (x.pair y).src (x.pair y).tgt (x.pair y).total
      (z + √(r^2-x.rate^2)*w.g.d a.1 b.1) ≤ 0 := by
  have lim : Tendsto (fun ε => constant w x y * ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds (x := constant w x y) |>.mul
      (show Tendsto (fun ε => ε) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨τ,ht,tiny⟩ := short he (w.g.d a.1 b.1)
  obtain ⟨g⟩ := get_bridge two h.hx.rate small hx ht
  have sq : 0 ≤ r^2-x.rate^2 :=
    sub_nonneg.mpr (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx.le 2)
  have f : fee x.rate r τ ≤ 1 + √(r^2-x.rate^2)^2/(2*τ) := by
    rw [sq_sqrt sq]
  have u := g.hotU.cool ht.1 (s := 0) le_rfl (by simp) tiny
  rw [zero_mul] at u
  have tab := h.bill g he u (g.hotV.cool ht.1 (sqrt_nonneg _) f tiny)
    (g.hotR.cool ht.1 (sqrt_nonneg _) f tiny)
  have k := tab.le
  have mass := g.hotU.mass w b.1
  rw [exp_zero] at mass
  have v : w.Valid (g.u.rack b.1) := g.hotU.valid
  rwa [call_diag x y v ((h.hx.pair h.hy).safe h.bal) tab.safe,
    le_antisymm mass.2 mass.1, one_mul] at k

private lemma cauchy {d p r v : ℝ} (hp : |p| ≤ r) :
    √(r^2-p^2)*d + v*p ≤ r * √(d^2 + v^2) := by
  have sq : √(r^2-p^2)^2 = r^2-p^2 :=
    sq_sqrt (sub_nonneg.mpr (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2))
  have hr := (abs_nonneg p).trans hp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow r, sq_sqrt (by positivity),
    show r^2*(d^2+v^2) = (√(r^2-p^2)^2+p^2)*(d^2+v^2) by rw [sq]; ring]
  linarith [sq_nonneg (√(r^2-p^2)*v - d*p)]

/-- Given a joint win at price z, two individual wins at prices summing to z minus
the geometric motion bound. In each individual win we allow an additional ordinary
gate (at site a respectively b), reading the label. -/
theorem transfer (two : Crossing.TwoOrders.{0,0})
    (hx : x.Legal w.t w.k) (hy : y.Legal w.t w.k) (a b : H × ℝ)
    (small : Slack w.t L r) (win : (x.pair y).Win w z) :
    ∃ u v, u+v = z-r*w.g.dist a b ∧ Plus w x a u ∧ Plus w y b v := by
  by_contra! no
  let p := z-r*w.g.dist a b - (x.bill+y.bill) - (b.2-a.2)*x.rate
  have h : Blocked w x y a b p :=
    ⟨hx,hy,win.balance, fun u v e => no u v (by rw [e]; unfold p; ring)⟩
  have k : |x.rate| < r := by
    obtain ⟨_,g,s⟩ := small
    exact (Offer.rate_bound hx hy s win).trans_lt g
  apply win.pos.not_ge
  refine (w.law.anti ((hx.pair hy).safe win.balance) ?_).trans (h.shut two small k)
  change z - r*√(w.g.d a.1 b.1 ^ 2 + (a.2-b.2)^2) - _ - _ + _ ≤ z - (x.bill+y.bill)
  linarith [cauchy (d := w.g.d a.1 b.1) (v := a.2-b.2) k.le]

end CrossingTest

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

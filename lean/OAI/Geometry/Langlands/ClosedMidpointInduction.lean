module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Closed midpoint induction. -/

public section

open Set
namespace OAI.Geometry.Langlands

theorem of_closed_midpoint {P : ℝ → Prop} {a b t : ℝ}
    (ha : P a) (hb : P b)
    (mid : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → P x → P y → P ((x + y) / 2))
    (hc : IsClosed (Icc a b ∩ {x | P x}))
    (hat : a ≤ t) (htb : t ≤ b) : P t := by
  have hab := hat.trans htb
  obtain ⟨x, hx, max⟩ := (isCompact_Icc.inter_right hc).exists_isMaxOn
    (show (Icc a t ∩ _).Nonempty from ⟨a, ⟨le_rfl, hat⟩, ⟨le_rfl, hab⟩, ha⟩)
    continuousOn_id
  obtain ⟨y, hy, min⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn
    (show (Icc t b ∩ _).Nonempty from ⟨b, ⟨htb, le_rfl⟩, ⟨hab, le_rfl⟩, hb⟩)
    continuousOn_id
  have hxy := hx.1.2.trans hy.1.1
  have hm := mid x hx.2.1 y hy.2.1 hxy hx.2.2 hy.2.2
  have hm₁ : a ≤ (x + y) / 2 := hx.1.1.trans (by linarith)
  have hm₂ : (x + y) / 2 ≤ b := le_trans (by linarith) hy.1.2
  have hyx : y ≤ x := by
    rcases le_total ((x + y) / 2) t with h | h
    · have : (x + y) / 2 ≤ x := max ⟨⟨hm₁, h⟩, ⟨hm₁, hm₂⟩, hm⟩
      linarith
    · have : y ≤ (x + y) / 2 := min ⟨⟨h, hm₂⟩, ⟨hm₁, hm₂⟩, hm⟩
      linarith
  rw [le_antisymm (hy.1.1.trans hyx) hx.1.2]
  exact hx.2.2

theorem convexOn_univ_of_mid {f : ℝ → ℝ} (hc : Continuous f)
    (mid : ∀ x y, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [show a = 1 - b by linarith]
  refine of_closed_midpoint (P := fun t =>
    f ((1 - t) * x + t * y) ≤ (1 - t) * f x + t * f y)
    (by simp) (b := 1) (by simp) ?_ ?_ hb (by linarith)
  · intro s _ t _ _ hs ht
    rw [show (1 - (s + t) / 2) * x + (s + t) / 2 * y =
      ((1 - s) * x + s * y + ((1 - t) * x + t * y)) / 2 by ring]
    apply (mid ..).trans
    linear_combination hs / 2 + ht / 2
  · exact isClosed_Icc.inter (isClosed_le (by fun_prop) (by fun_prop))

end OAI.Geometry.Langlands

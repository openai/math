module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Basics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Basic rate and weight arithmetic
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

namespace Cyl.Rates

theorem continuousAt_s {v : Rates} (h : 0 < v.κ) : ContinuousAt Rates.s v := /-impl-/
  continuousAt_const.add (continuousAt_const.div (continuousAt_apply ..) h.ne')

theorem window {v : Rates} (hv : 0 < v.κ) {a w : ℝ} (h : |v.s - a| < w) :
    ∀ᶠ z in nhds v, |z.s - a| < w := /-impl-/
  ((continuousAt_s hv).sub continuousAt_const).abs.eventually (gt_mem_nhds h)

end Cyl.Rates

namespace Source
open scoped Price

open Cyl Set

theorem Config.α_pos (c : Config) : 0 < c.α := /-impl-/ by
  unfold α; positivity

theorem Config.Nα (c : Config) : c.N * c.α = 1 - 0.5 * c.α := /-impl-/ by
  unfold α; price

theorem isOpen_good (c : Config) : IsOpen {v : Rates | Good c v} := /-impl-/ by
  refine isOpen_iff_mem_nhds.2 ?_
  intro v hv
  change Good c v at hv
  have ck : ContinuousAt Rates.κ v := continuousAt_apply ..
  have ca (i) : ContinuousAt (fun v : Rates => v.α i) v :=
    (continuousAt_apply ..).div ck hv.pos.ne'
  have near (i) : ∀ᶠ w : Rates in nhds v, |w.α i - c.α| < c.α ^ 3 :=
    ((ca i).sub continuousAt_const).abs.eventually (gt_mem_nhds (hv.near i))
  filter_upwards [
      ck.eventually (lt_mem_nhds hv.pos), ck.eventually (gt_mem_nhds hv.small),
      Filter.eventually_all.mpr near,
      ((ca 1).sub (ca 0)).eventually (lt_mem_nhds hv.gap),
      (Rates.continuousAt_s hv.pos).eventually (lt_mem_nhds hv.reg)]
    with w p s a b r
  exact ⟨⟨p, s, a, b⟩, hv.many, hv.deep, r⟩

namespace Good

variable {c : Config} {v : Rates} (h : Good c v)
include h

theorem α_small : c.α ≤ 0.000001 := /-impl-/ by
  price only [h.many, c.α_pos, c.Nα]

theorem α_bounds (i : Fin 2) : v.α i ∈ Icc (0.999 * c.α) (1.001 * c.α) := /-impl-/ by
  price only [h.near i, c.α_pos, h.α_small]

theorem α_range (i : Fin 2) : v.α i ∈ Ioo 0 0.000002 := /-impl-/ by
  price only [h.α_bounds i, c.α_pos, h.α_small]

theorem window₀ (i : Fin 2) :
    c.N * v.α i ∈ Icc (1 - 0.501 * c.α) (1 - 0.499 * c.α) := /-impl-/ by
  price only [h.near i, c.α_pos, h.α_small, c.Nα]

theorem window₁ (i : Fin 2) :
    (c.N + 1 : ℝ) * v.α i ∈ Icc (1 + 0.499 * c.α) (1 + 0.501 * c.α) := /-impl-/ by
  price only [h.near i, c.α_pos, h.α_small, c.Nα]

theorem b_eq (i : Fin 2) : v.b i = v.κ * v.α i := /-impl-/ by
  unfold Rates.α
  price only [h.pos]

theorem ordered : v.Ordered := /-impl-/ by
  constructor <;> price only [h.α_range 0, h.α_range 1, h.pos, h.gap, c.α_pos, h.b_eq 0, h.b_eq 1]

theorem deep_α : 10^11 ≤ c.α * c.D := /-impl-/ by
  price only [h.deep, h.α_small, c.α_pos, c.Nα]

theorem m_bounds : m v ∈ Icc (v.s - 0.501) (v.s - 0.5) := /-impl-/ by
  unfold m
  price! only [h.α_range 0, h.α_range 1]

theorem κs : v.κ * (v.s - 1/2) = 1 := /-impl-/ by
  unfold Rates.s
  price only [h.pos]

theorem small_reg : v.κ * (c.W : ℝ) ≤ 0.002 := /-impl-/ by
  price only [h.reg, h.κs, h.pos, h.small]

theorem m_high : 100 + 800 * (c.W : ℝ) < m v := /-impl-/ by
  price only [h.pos, h.small, h.κs, h.m_bounds.1, h.reg]

theorem m_large : 100 < m v := /-impl-/
  lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h.m_high

theorem m_positive : 0 < m v := /-impl-/
  lt_trans (by norm_num) h.m_large

end Good
end Source

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

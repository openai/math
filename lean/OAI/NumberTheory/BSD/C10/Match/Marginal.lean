module

public import OAI.NumberTheory.BSD.C10.Match.CapEnds
import Mathlib.Tactic.LinearCombination

/-!
# Marginal inequalities at capped endpoints

Combinatorial consequences of `PressureAx` for marginal pressure
costs (effects of adding one more penalty):
stronger targets make any other strengthening more profitable.

We use this to compare different endpoint penalty sizes in a
`CapEnds` situation: when width does not exceed total mass, adding a
penalty at the upper endpoint has no effect. Adding at the lower
endpoint simultaneously with raising width has uniformly controlled
effect.
-/

public section

noncomputable section
namespace OAI.NumberTheory.BSD
open Filter Penalty
open scoped Topology

variable {L : Type*} [Lattice L] [BoundedOrder L]
    {r : L → ℝ} {W : ℝ → Penalty L → ℝ}

namespace PressureAx

variable (h : PressureAx r W)
include h

/-- Cross effect: moving a penalty from `x` to `y` is more profitable
when the surrounding targets are higher. -/
theorem move_mono_push {α : Type*} (p : Penalty α) {f g : α → L}
    (hfg : ∀ i ∈ p, f i ≤ g i)
    (t d : ℝ) {x y : L} (hxy : x ≤ y) :
    W t (one d y + p.push f) - W t (one d x + p.push f) ≤
      W t (one d y + p.push g) - W t (one d x + p.push g) := by
  have h0 := h.sort_pair t (one d (y, x) + p.push (fun i => (f i, g i))) 0
  have hlo : p.push (fun i => f i ⊓ g i) = p.push f :=
    p.push_congr fun i hi => inf_eq_left.mpr (hfg i hi)
  have hhi : p.push (fun i => f i ⊔ g i) = p.push g :=
    p.push_congr fun i hi => sup_eq_right.mpr (hfg i hi)
  simp only [add_zero, add_push, one_push, push_push, hlo, hhi, inf_eq_right.mpr hxy,
    sup_eq_left.mpr hxy] at h0
  linear_combination h0

theorem merge_const_singleton {α : Type*} (p : Penalty α) (t : ℝ) (x : L) :
    W t (p.push fun _ => x) = W t (one p.mass x) := by
  simpa using h.merge_const t p x 0

private theorem merge_const_prepend {α : Type*} (p : Penalty α) (x : L)
    (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    W t (one d x + p.push fun _ => x) = W t (one (d + p.mass) x) := by
  rw [h.comm, h.merge_const, h.comm]
  simpa using h.merge t hd p.mass_nonneg x 0

theorem w_const {p : Penalty L} {x : L} (hp : ∀ y ∈ p, y = x) (t : ℝ) :
    W t p = W t (one p.mass x) := by
  rw [← h.merge_const_singleton p t x]
  exact congrArg (W t) (p.push_id.symm.trans (p.push_congr hp))

/-- The all-at-`x` lower bound. -/
theorem w_const_le {p : Penalty L} {x : L} (hp : ∀ y ∈ p, x ≤ y) (t : ℝ) :
    W t (one p.mass x) ≤ W t p := by
  rw [← h.merge_const_singleton p t x]
  conv_rhs => rw [← p.push_id]
  exact h.push_mono t p (fun _ hi => congrArg r (inf_eq_left.mpr (hp _ hi)))

end PressureAx

namespace C10

variable {a b : L} {c s : ℝ} (e : CapEnds r W a b c s) (h : PressureOK r W)

namespace CapEnds

include h in
private theorem le_cap_lim {x : L} {m t v : ℝ}
    (he : Tendsto (fun t => capCost r W x t t) atTop (𝓝 m)) (ht : 0 ≤ t + v) :
    capCost r W x t v ≤ m := by
  apply ge_of_tendsto he
  filter_upwards [eventually_ge_atTop t, eventually_ge_atTop v] with u hu hu'
  exact h.capCost_mono x ht hu hu'

include e h

theorem cap_le {t v : ℝ} (ht : 0 ≤ t + v) :
    capCost r W a t v ≤ c :=
  le_cap_lim h e.lo ht

theorem cap_zero {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    capCost r W b t v = 0 :=
  le_antisymm (le_cap_lim h e.hi (add_nonneg ht hv)) (h.capCost_nonneg _ ht hv)

theorem cost_nonneg : 0 ≤ c :=
  (h.capCost_nonneg a (t := 0) (s := 0) le_rfl le_rfl).trans (e.cap_le h (by simp))

theorem w_upper {t m : ℝ} (ht : 0 ≤ t) (hm : t ≤ m) :
    W t (one m b) = t * r b := by
  have eq := e.cap_zero h ht (sub_nonneg.mpr hm)
  rwa [capCost, add_sub_cancel, sub_eq_zero, eq_comm] at eq

theorem w_lower {t m : ℝ} (hm : 0 ≤ m) :
    t * r a - c ≤ W t (one m a) := by
  have h0 := e.cap_le h (show 0 ≤ t + (m - t) by rwa [add_sub_cancel])
  rw [capCost, add_sub_cancel] at h0
  exact sub_le_comm.mp h0

/-- Once total mass covers width, an upper-endpoint penalty can be added
for free, regardless of the previous targets below that endpoint. -/
theorem add_upper (p : Penalty L) (hp : ∀ x ∈ p, x ≤ b)
    {t d : ℝ} (ht : t ≤ p.mass) (hd : 0 ≤ d) :
    W t (one d b + p) = W t p := by
  rcases le_total t 0 with ht0 | ht0
  · rw [h.vanishes ht0, h.vanishes ht0]
  apply le_antisymm (h.cons_le _ hd _ _)
  apply sub_nonpos.mp
  have h0 := h.move_mono_push p (f := id) (g := fun _ => b) hp t d (le_top (a := b))
  rw [h.top _ hd, h.top _ hd, push_id] at h0
  refine h0.trans ?_
  rw [h.merge_const_singleton, h.merge_const_prepend _ _ _ hd, e.w_upper h ht0 ht,
    e.w_upper h ht0 (le_add_of_nonneg_of_le hd ht), sub_self]

/-- Effect of simultaneously adding a lower endpoint penalty and
compensating by width. In the regime where the total mass covers width
with a large margin, and width is large itself, the change is close to
`d * r a`, uniformly in `d ≥ 0`. -/
theorem add_lower (p : Penalty L) (hp : ∀ x ∈ p, a ≤ x)
    (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    W t p + d * r a - W (t+d) (one d a + p) ≤
      c - capCost r W a t (p.mass - t) := by
  have h0 := h.move_mono_push p (f := fun _ => a) (g := id) hp (t+d) d (bot_le (a := a))
  rw [h.bot _ hd, h.bot _ hd, push_id, add_sub_cancel_right,
    h.merge_const_prepend _ _ _ hd, h.merge_const_singleton] at h0
  rw [capCost, add_sub_cancel]
  linear_combination h0 + e.w_lower h (t := t+d) (add_nonneg hd p.mass_nonneg)

end CapEnds
end C10
end OAI.NumberTheory.BSD

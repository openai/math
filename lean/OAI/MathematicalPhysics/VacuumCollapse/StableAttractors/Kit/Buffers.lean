module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

/-!
# Ordinary bounds via diverging buffers

A few ultrafilter conveniences including the saturation argument `buffer`:
to produce ordinary constants for an internal property, it suffices to prove
it for arbitrary diverging constants. This avoids monotonicity checks.
Used for seats, ink and maps.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Buffers

set_option autoImplicit false
open Filter Topology

open Set

def Large (C : ℋ ℝ) := ∀ b : ℝ, Ev (b ≤ C)

lemma buffer {P : ℋ (ℝ → Prop)} (h : ∀ C : ℋ ℝ, Large C → Ev (P C)) :
    ∃ C : ℝ, 0 < C ∧ Ev (P C) := by
  have he : ∀ᶠ C in atTop, Ev (P C) :=
    Spillover.standard fun C hC => h C (tendsto_atTop.1 hC)
  exact ((eventually_gt_atTop 0).and he).exists

lemma inv_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ :=
  (inv_le_inv₀ (ha.trans_le hab) ha).mpr hab

lemma box {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Icc a⁻¹ a ⊆ Icc b⁻¹ b :=
  Icc_subset_Icc (inv_le ha hab) hab

namespace Large
variable {C : ℋ ℝ} (h : Large C)
include h

lemma above {x : ℋ ℝ} {a} (hx : Cv x a) : Ev (x ≤ C) :=
  ((hx.ev (ge_mem_nhds (lt_add_one a))).and (h (a+1))).mono fun e => e.1.trans e.2

lemma below {b : ℝ} (hb : 0 < b) : Ev (C⁻¹ ≤ b) := by
  evt [h b⁻¹] with e
  simpa using inv_le (inv_pos.mpr hb) e

lemma within {x : ℋ ℝ} {a} (hx : Cv x a) (ha : 0 < a) :
    Ev (x ∈ Icc C⁻¹ C) := by
  evt [h.above hx, h.below (half_pos ha), hx.ev (le_mem_nhds (half_lt_self ha))] with hi lo hx
  exact ⟨lo.trans hx, hi⟩

lemma pos : Ev (0 < C) := (h 1).mono fun e => zero_lt_one.trans_le e

lemma upper {E : Type} [NormedAddCommGroup E] {x : ℋ E} {r : ℋ ℝ}
    (hx : ordinary.Dom x r) (hr : Ev (0 ≤ r)) : Ev (‖x‖ ≤ C * r) := by
  obtain ⟨b, g⟩ := hx
  evt [g, hr, h b] with g hr e
  rw [abs_of_nonneg hr] at g
  exact g.trans (mul_le_mul_of_nonneg_right e hr)

lemma bound {E : Type} [NormedAddCommGroup E] {x : ℋ E} (hx : ordinary.Dom x 1) :
    Ev (‖x‖ ≤ C) := by
  simpa using h.upper hx (by evt []; exact zero_le_one)

lemma lower {r : ℋ ℝ} (hx : ordinary.Dom (1 : ℋ ℝ) r) (hr : Ev (0 ≤ r)) : Ev (C⁻¹ ≤ r) := by
  evt [h.upper hx hr, h.pos] with g p
  rw [← one_div]
  exact (div_le_iff₀' p).mpr (by simpa using g)

end Large

lemma approach {E : Type} [PseudoMetricSpace E] {x : ℋ E} {p} (hx : Cv x p)
    {ε : ℝ} (hp : 0 < ε) : Ev (dist x p ≤ ε) :=
  hx.ev (Metric.closedBall_mem_nhds p hp)

lemma cv_close {E : Type} [PseudoMetricSpace E] {x : ℋ E} {p} {w : ℋ ℝ}
    (hw : Cv w 0) (h : Ev (dist x p ≤ w)) : Cv x p := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  exact (h.and (hw.ev (gt_mem_nhds hε))).mono fun e => lt_of_le_of_lt e.1 e.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Buffers

module

public import OAI.NumberTheory.Langlands.RankedDegree
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Lipschitz majorants of degree
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open Filter Topology

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
variable (D : Degree L) {t : ℝ}

/-- Lipschitz regularization. -/
def reg (D : Degree L) (t : ℝ) (x : L) : ℝ :=
  (⨆ y, D y - ↑(t * rdist y x)).toReal
private theorem sub_iff {a : EReal} {b c : ℝ} : a - ↑b ≤ c ↔ a ≤ ↑(c + b) := by
  rw [EReal.coe_add]
  exact EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

theorem coe_reg (ht : 0 ≤ t) (x : L) :
    (D.reg t x : EReal) = ⨆ y, D y - ↑(t * rdist y x) := by
  refine EReal.coe_toReal ?_ ?_
  · obtain ⟨c, hc⟩ := D.bounded
    refine (lt_of_le_of_lt (iSup_le fun y => sub_iff.mpr ((hc y).trans
      (EReal.coe_le_coe_iff.mpr ?_))) (EReal.coe_lt_top c)).ne
    exact le_add_of_nonneg_right (mul_nonneg ht (rdist_nonneg ..))
  · apply ne_of_gt
    refine lt_of_lt_of_le ?_ (le_iSup (fun y => D y - ↑(t * rdist y x)) ⊥)
    rw [bot, zero_sub, ← EReal.coe_neg]
    exact EReal.bot_lt_coe _

theorem reg_le_iff (ht : 0 ≤ t) (x : L) (a : ℝ) :
    D.reg t x ≤ a ↔ ∀ y, D y ≤ ↑(a + t * rdist y x) := by
  rw [← EReal.coe_le_coe_iff, D.coe_reg ht, iSup_le_iff]
  exact forall_congr' fun _ => sub_iff

theorem le_reg_add (ht : 0 ≤ t) (x y : L) :
    D y ≤ ↑(D.reg t x + t * rdist y x) :=
  (D.reg_le_iff ht _ _).mp le_rfl _

theorem le_reg (ht : 0 ≤ t) (x : L) : D x ≤ ↑(D.reg t x) := by
  simpa only [rdist_self, mul_zero, add_zero] using D.le_reg_add ht x x

theorem reg_anti {s : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (x : L) : D.reg t x ≤ D.reg s x :=
  (D.reg_le_iff (hs.trans h) _ _).mpr fun y => (D.le_reg_add hs x y).trans
    (EReal.coe_le_coe_iff.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right h (rdist_nonneg ..))))

theorem reg_sub_le (ht : 0 ≤ t) (x y : L) :
    D.reg t x - D.reg t y ≤ t * rdist x y := by
  rw [sub_le_iff_le_add', D.reg_le_iff ht]
  intro z
  refine (D.le_reg_add ht y z).trans (EReal.coe_le_coe_iff.mpr ?_)
  linarith [mul_le_mul_of_nonneg_left (rdist_triangle z x y) ht]

theorem lipschitz_reg [MetricSpace L] [RankMetric L] (ht : 0 ≤ t) :
    LipschitzWith ⟨t, ht⟩ (D.reg t) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_rdist, abs_sub_le_iff]
    exact ⟨D.reg_sub_le ht x y, by rw [rdist_comm]; exact D.reg_sub_le ht y x⟩

theorem tendsto_reg (x : L) : Tendsto (fun t => (D.reg t x : EReal)) atTop (𝓝 (D x)) := by
  let := Ranked.metricSpace L
  refine tendsto_order.2 ⟨fun _ h => (eventually_ge_atTop 0).mono
    (fun _ ht => h.trans_le (D.le_reg ht x)), fun b hb => ?_⟩
  obtain ⟨a, ha, hab⟩ := EReal.exists_between_coe_real hb
  obtain ⟨δ, hδ, hn⟩ := Metric.eventually_nhds_iff.mp (D.usc x _ ha)
  obtain ⟨c, hc⟩ := D.bounded
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((c - a) / δ)] with t ht ht'
  refine lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ((D.reg_le_iff ht _ _).mpr fun y => ?_)) hab
  by_cases h : rdist y x < δ
  · exact (@hn y h).le.trans (EReal.coe_le_coe_iff.mpr
      (le_add_of_nonneg_right (mul_nonneg ht (rdist_nonneg ..))))
  · exact (hc y).trans (EReal.coe_le_coe_iff.mpr (sub_le_iff_le_add'.mp
      (((div_le_iff₀ hδ).mp ht').trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) ht))))

end OAI.NumberTheory.Langlands.Degree

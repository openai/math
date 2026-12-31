module

public import OAI.NumberTheory.Langlands.Degree.Capacity
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Recovering degree from capacity
-/

public section

namespace OAI.NumberTheory.Langlands.Degree

open Filter
open scoped Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L)

theorem continuous_capacity (a : L) : Continuous (D.capacity a) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨rk a, rk_nonneg a⟩) ?_).continuous
  intro x y
  rw [Real.dist_eq, Real.dist_eq, mul_comm]
  exact D.abs_capacity_sub_le a x y

theorem antitone_capacity_sub (a : L) :
    Antitone (fun v => D.capacity a v - v*rk a) := by
  intro x y h
  dsimp
  linarith only [D.capacity_sub_le a h]

theorem le_capacity_sub (a : L) (v : ℝ) :
    D a ≤ ↑(D.capacity a v - v*rk a) := by
  by_cases hx : D a = ⊥
  · rw [hx]
    exact bot_le
  have hd := EReal.coe_toReal (D.ne_top a) hx
  rw [← hd, EReal.coe_le_coe_iff, le_sub_iff_add_le]
  exact D.le_capacity v le_rfl hd.le

theorem tendsto_capacity_sub (a : L) :
    Tendsto (fun v => ((D.capacity a v - v*rk a : ℝ) : EReal)) atTop (𝓝 (D a)) := by
  refine tendsto_order.mpr ⟨fun _ hb =>
    .of_forall fun _ => hb.trans_le (D.le_capacity_sub ..), fun b hb => ?_⟩
  let := Ranked.metricSpace L
  obtain ⟨r,hlo,hhi⟩ := EReal.exists_between_coe_real hb
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (D.usc a _ hlo)
  obtain ⟨C,hC⟩ := D.bounded
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((C-r)/δ)] with v hv hv'
  refine lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ?_) hhi
  rw [sub_le_iff_le_add]
  apply D.capacity_le_of_forall
  intro x hx d hd
  rcases lt_or_ge (dist x a) δ with hsmall | hbig
  · exact add_le_add (EReal.coe_le_coe_iff.mp (hd.trans (h hsmall).le))
      (mul_le_mul_of_nonneg_left (rk_mono hx) hv)
  · rw [dist_eq_rdist, rdist_of_le hx] at hbig
    linarith only [EReal.coe_le_coe_iff.mp (hd.trans (hC x)),
      (div_le_iff₀ hδ).mp hv', mul_le_mul_of_nonneg_left hbig hv]

theorem eventually_capacity_sub_le {a : L} (ha : D a ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in atTop, ∀ w, v ≤ w →
      (w-v)*(rk a-ε) ≤ D.capacity a w - D.capacity a v := by
  let d := (D a).toReal
  have hd : (d : EReal) ≤ D a := (EReal.coe_toReal (D.ne_top _) ha).le
  obtain ⟨C,hC⟩ := D.bounded
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((C-d)/ε)] with v hv hv'
  intro w hw
  rw [le_sub_comm]
  refine D.capacity_le_of_forall fun x hx p hp => ?_
  rcases le_total (rk a-ε) (rk x) with hlo | hhi
  · linarith only [mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hw), D.le_capacity w hx hp]
  · linarith only [mul_le_mul_of_nonneg_left hhi hv, (div_le_iff₀ hε).mp hv',
      EReal.coe_le_coe_iff.mp (hp.trans (hC x)), D.le_capacity w le_rfl hd,
      mul_nonneg (sub_nonneg.mpr hw) hε.le]

end OAI.NumberTheory.Langlands.Degree

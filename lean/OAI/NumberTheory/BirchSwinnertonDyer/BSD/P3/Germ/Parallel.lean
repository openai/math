module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductCost

/-! # Applying a fixed arrow to linearly many slots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ
open _root_.CategoryTheory CategoryTheory Limits Vol Precision Filter Probe Probe.RAb
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y Z : Ban ℂ S}

lemma negl_mul_n (P : Idx) {a : ℕ → ℝ≥0∞} (h : Tendsto a atTop (𝓝 0)) :
    Negl (fun N => (P.n N : ℝ≥0∞) * a N) := by
  have ht := ENNReal.Tendsto.const_mul h (a := (P.k : ℝ≥0∞)+1)
    (Or.inr (by finiteness))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => zero_le)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [ENNReal.div_le_iff]
  · rw [mul_right_comm _ (a N) (N : ℝ≥0∞)]
    have hh : P.n N ≤ (P.k+1)*N := by simpa [Idx.n, add_mul]
    gcongr
    exact_mod_cast hh
  · exact_mod_cast (show N ≠ 0 by omega)
  · finiteness

lemma good_diag (P : Idx) (f : X ⟶ Y) :
    IsGood (fun N => Ban.mapPi (fun _ : Fin (P.n N) => f)) := by
  intro t ht
  simp only [Ban.ocost_mapPi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact negl_mul_n P ((ocost_tendsto f).comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ

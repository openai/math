module

public import OAI.NumberTheory.Langlands.Degree.EnergyPointSlope
public import OAI.NumberTheory.Langlands.EnergySamples
import OAI.NumberTheory.Langlands.CompatDense

/-!
# Slope via sampled grids

Sampling a prox point is controlled cellwise by prox speed. Approximate
any chain sampled from the input by chains sampled from prox points; the
grid bounds pass through the closed slope condition on grid points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal NNReal
open _root_.MeasureTheory Set

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

variable (hD : D.hn.L2)

include hD

open _root_.Filter Topology

variable {X : Score2 L} {b : ℝ}

theorem prox_grid_le {n} (C : FlagChain L n) (h : C.Samples (D.prox X)) :
    D.gridEnergy C ≤ ENNReal.ofReal (dist (D.prox X) X ^ 2) := by
  let E := D + X.degree
  have d : E.hn.L2 := D.tilt_l2 hD X
  have g : C.Samples E.hn := by rw [← E.hn2_eq d]; exact h
  have r k : D.Regular (C.cut k) :=
    (D.regular_score X _).mp (E.regular_tight d (E.tight_of_samples C g k))
  rw [D.gridEnergy_eq C (fun k => (r k).finite),C.dist_sq_sum_slice _ _ h.aligned,
    ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine Finset.sum_le_sum fun i _ => ?_
  change _ ≤ ENNReal.ofReal (dist (E.hn2.slice2 _) _ ^ 2)
  rw [E.chain_slice C d g]
  unfold E
  rw [D.slice_add_score X (C.le i) (r _).finite (r _).finite]
  exact energy_le_dist_sq_prox _ (D.chain_l2 C r i) (X.slice2 _)

theorem speed_of_slope (h : D.potential.SlopeLe X b) : dist (D.prox X) X ≤ b := by
  have p := h.speed_le zero_lt_one
  have e := (D.potentialFacts hD).prox (t := 1) zero_lt_one X
  rw [NNReal.coe_one,one_smul] at e
  rwa [div_one,e,dist_comm] at p

theorem slope_samples (h : D.potential.SlopeLe X b) {n} (C : FlagChain L n)
    (hc : C.Samples X) {s} (hs : Antitone s) :
    D.potential.SlopeLe (C.point s) b := by
  let t (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)
  have ht i : 0 < t i := by unfold t; positivity
  let Z i := X.scale (t i)⁻¹
  let Y i := (D.prox (Z i)).scale (t i)
  have v i : dist (D.prox (Z i)) (Z i) ≤ b :=
    D.speed_of_slope hD (D.slope_dilate hD h (inv_pos.mpr (ht i)))
  have w i : dist (Y i) X ≤ t i * b := by
    have r := dist_dilate (D.prox (Z i)) (Z i) (ht i).le
    have z : dilate (t i) (Z i) = X := by
      unfold Z
      rw [← Score2.dilate_eq,dilate_dilate _ (ht i).le (inv_nonneg.mpr (ht i).le),
        mul_inv_cancel₀ (ht i).ne',one_dilate]
    rw [z,Score2.dilate_eq] at r
    exact r.le.trans (mul_le_mul_of_nonneg_left (v i) (ht i).le)
  have hy : Tendsto Y atTop (𝓝 X) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) w (by
      simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const b)
  let := Ranked.metricSpace L
  obtain ⟨B,hb,l⟩ := C.approx_samples hy hc
  refine Concave.slopeLe_of_tendsto (FlagChain.tendsto_point hs l)
    tendsto_const_nhds (.of_forall fun i => ?_)
  have hsamp : (B i).Samples (D.prox (Z i)) :=
    (hb i).mono ((D.prox (Z i)).map_level (by
      exact fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_right ..)))
  exact D.slope_of_grid hD (B i) hs h.nonneg ((D.prox_grid_le hD (B i) hsamp).trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (v i) _)))

theorem slope_grid_iff (hb : 0 ≤ b) :
    D.potential.SlopeLe X b ↔ ∀ {n : ℕ} (C : FlagChain L n),
      C.Samples X → D.gridEnergy C ≤ ENNReal.ofReal (b ^ 2) := by
  constructor
  · intro h n C hc
    have r := FlagChain.strictAnti_ramp (n := n)
    exact D.grid_of_slope hD C r (D.slope_samples hD h C hc r.antitone)
  · intro g
    refine Concave.slopeLe_of_tendsto X.tendsto_binApprox tendsto_const_nhds
      (.of_forall fun k => ?_)
    obtain ⟨n,C,s,hs,hc,e⟩ := sample_bin X k
    rw [← e]
    exact D.slope_of_grid hD C hs.antitone hb (g C hc)

theorem slopeFacts : D.SlopeFacts where
  point_iff C _ hs _ hb :=
    ⟨D.grid_of_slope hD C hs,D.slope_of_grid hD C hs.antitone hb⟩
  point_le C _ hs _ hb := D.slope_of_grid hD C hs hb
  map {X} _ _ h _ hf hy :=
    (D.slope_grid_iff hD h.nonneg).mpr fun C hc =>
      (D.slope_grid_iff hD h.nonneg).mp h C
        (hc.mono (by rw [hy]; exact X.map_level hf))
  grid_iff _ _ := D.slope_grid_iff hD

end Degree

end OAI.NumberTheory.Langlands

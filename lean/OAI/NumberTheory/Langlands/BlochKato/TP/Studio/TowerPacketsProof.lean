module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TowerPackets
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TowerZeros
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spectral.SpectralSheets
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SparseKernel.SparseKernelProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spectral.Supplies.Compensate
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Profile
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.NumberTheory.Langlands.UnitDecay

/-!
# Tower packet construction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open _root_.MeasureTheory

private lemma freq_thin {μ : Measure ℝ} (h : FrequencyBound μ) : Thin μ.support := by
  obtain ⟨K,hK,g⟩ := integral_bound_neg_rpow_log (by norm_num : (1:ℝ) < 2)
  obtain ⟨C,hC,w⟩ := h.growth
  refine ⟨2*(K*C), by positivity, fun S hs t => ?_⟩
  obtain ⟨hi,le⟩ := g μ 0 C le_rfl hC (by simpa) t
  rw [zero_add] at le
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by norm_num))
  have H := sum_le_hasSum S (fun i _ => by positivity) (h.hasSum_integral hi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hv := ENNReal.toReal_mono (h.measure_singleton_ne_top u) (h.lower u (hs hu))
  rw [ENNReal.toReal_one] at hv
  rw [smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity) hv) (by norm_num))
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_abs (u-t),sq_nonneg (|u-t|-1)]

open FundamentalCurve

private lemma supp {B : Base} (T : Tower B) (ρ : UDual T.K) :
    (T.edgeMeasure ρ).support ⊆ (Wave.freq ρ).support :=
  (Measure.AbsolutelyContinuous.rfl.smul_left _).support_mono

theorem towerPackets [HaveWave] [TowerZeros] : TowerPackets where
  exists_packets T := by
    intro
    have freq := (HaveWave.laws T).spectral.bound
    have sparse : Spectral.Sparse T.edgeMeasure := by
      refine ⟨fun ρ => (freq_thin (freq ρ)).mono (supp T ρ), ?_,
        fun ρ hρ hz => TowerZeros.gap T ρ hρ (supp T ρ hz)⟩
      intro ρ
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      simpa [Real.rpow_neg (by positivity : (0:ℝ) ≤ 1 + |(_ : ℝ)|)] using
        (freq ρ).growth.integrable_neg_rpow_log (by norm_num : (1:ℝ) < 2)
    obtain ⟨P,hs,hf⟩ := Spectral.Sparse.packets SparseKernel.build sparse
    exact ⟨P,hs.hasEnergy, hf, hs.compensates Minus.profile
      (fun ρ hρ _ ht => TowerZeros.zeros T ρ hρ (supp T ρ ht))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Bounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyQuad
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleConv
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import OAI.NumberTheory.Langlands.CompactFourierBasic

/-!
# Symmetries and contraction
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup ArithmeticIntersections

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

open scoped _root_.Matrix Analysis.Langlands.Frobenius

private lemma sample_shrink {g : TimeGroup G → ℝ} (hg : Integrable g (kappa G))
    (g0 : 0 ≤ g) (g1 : (∫ x, g x ∂kappa G) = 1) (ρ : UDual G) (t : ℝ) (A : ρ.Mat) :
    ‖A * sample (fun z => (g z : ℂ)) ρ t‖ ≤ ‖A‖ := by
  rw [sample_eq_integral (F := fun z => (g z : ℂ)) hg.ofReal]
  rw [← integral_const_mul_of_integrable]
  · refine (norm_integral_le_of_norm_le (hg.mul_const ‖A‖) (.of_forall fun z => ?_)).trans ?_
    · rw [Matrix.mul_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (g0 _)]
      exact le_of_eq (congrArg _ (Matrix.frobenius_norm_mul_unitary _
        ((TimeMode.urep (ρ,t)).unitary z⁻¹)))
    · rw [integral_mul_const, g1, one_mul]
  · exact (TimeMode.urep (ρ,t)).integrable_fourier hg.ofReal

theorem mobile (S : Set Nat.Primes) (h : Nat.Primes → Measure G) :
    Mobile (modeEnergy S h) where
  shift {f} hf z := by
    unfold modeEnergy
    exact spectralEnergy_mul_right (modeMeasure S h) (F := fun z => (f z : ℂ)) hf.ofReal z
  inv {f} hf := by
    have q (ρ : UDual G) (t : ℝ) :
        sample (fun z => (f z⁻¹ : ℂ)) ρ t = (sample (fun z => (f z : ℂ)) ρ t)ᴴ := by
      simpa using sample_conj_inv hf.ofReal ρ t
    simp [modeEnergy, spectralEnergy, hsSq_eq_norm_sq, q]
  conv {f g} hf hg g0 g1 := by
    unfold modeEnergy
    refine spectralEnergy_mono (modeMeasure S h) fun ρ t => ?_
    rw [sample_mulConv_real hg hf]
    exact sample_shrink hg g0 g1 ρ t _

theorem waveBounds [TinyTheory.{u}] [WaveTheory.{u}]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G}
    (hw : IsLieWave S h W) : WaveBounds (frame W) (cost S h) := by
  apply bounds hw (mobile S h)
  intro a b
  have e : (fun z => ((a+b).signal z : ℂ)) =
      (fun z => (a.signal z : ℂ)) + (fun z => (b.signal z : ℂ)) := by
    funext z
    rw [Profile.signal_add, Profile.add_apply, Complex.ofReal_add]
    rfl
  unfold cost modeEnergy
  rw [e]
  exact le_self_add.trans_eq (spectralEnergy_parallelogram _
    a.signal.integrable.ofReal b.signal.integrable.ofReal)

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

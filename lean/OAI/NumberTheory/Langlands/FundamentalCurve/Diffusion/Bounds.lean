module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Shake
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyTheory.TinySpec
import OAI.LieTheory.Langlands.Ops
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Leak
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.TimeGroup.Test
public import OAI.NumberTheory.Langlands.LieInstance

/-!
# Wave estimates
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup ArithmeticIntersections

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

def cost (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (a : Profile G) :=
  modeEnergy S h a.signal

variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G}


lemma cost_smul (c : NNReal) (a : Profile G) :
    cost S h (c • a) = (c : ℝ≥0∞)^2 * cost S h a := by
  unfold cost modeEnergy
  rw [show (fun z => ((c • a).signal z : ℂ)) =
    ((c : ℝ) : ℂ) • (fun z => (a.signal z : ℂ)) from by funext z; simp, spectralEnergy_smul]
  rw [← ofReal_norm]; simp

theorem bounds [TinyTheory.{u}] [WaveTheory.{u}]
    (hw : IsLieWave S h W) (hm : Mobile (modeEnergy S h))
    (ha : ∀ a b, cost S h (a+b) ≤ 2 * (cost S h a + cost S h b)) :
    WaveBounds (frame W) (cost S h) where
  smooth hs := hw.cost.finite (signal_test hs)
  add := ha
  smul := cost_smul
  upper := wave_upper hw.toIsWaveForm hw.cost
  lower := wave_lower hm hw.cost
  small a := by
    rcases exists_view a with ⟨T,va⟩
    let U := {z : TimeGroup G | |z.1.toAdd| < T + 1}
    have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hs : tsupport a ⊆ U := fun z hz =>
      lt_of_le_of_lt (show |z.1.toAdd| ≤ T from va.tsupp hz) (by linarith)
    have hw' : U ⊆ window G (T+1) := fun z hx => show |z.1.toAdd| ≤ _ from le_of_lt hx
    rcases TinyTheory.sequence hw.spectrum (T+1) with ⟨C,f,v,hv,hl⟩
    let c : NNReal := ⟨T, va.pos.le⟩
    refine ⟨U,hU,hs,fun n => c • f n,c * C,?_,fun n => ?_⟩

    · simp only [cost_smul]
      have hc : (c : ℝ≥0∞)^2 ≠ ∞ := by finiteness
      simpa only [mul_zero, cost, comp_def] using ((ENNReal.continuous_const_mul hc).tendsto _).comp hl
    rcases hv n with ⟨hcv,hf,hb,hu⟩
    refine ⟨?_, ?_, ?_, fun z => ?_, fun z hz => ?_⟩
    · rw [show (c • f n).toFun = fun z => (c:ℝ) * f n z from rfl,
        funext hf]
      exact isC_const.mul (smooth_time.postcomp hcv)
    · rw [Profile.mass_smul]
      gcongr; linarith [(f n).moment_nonneg]
    · rw [Profile.moment_smul]
      gcongr; linarith [(f n).mass_nonneg]
    · by_cases hz : a z = 0
      · rw [hz]; exact Profile.nonneg_apply _ _
      rw [Profile.smul_apply]
      exact (va.le z).trans (le_mul_of_one_le_right va.pos.le
        (hu z (hw' (hs (subset_closure hz)))).1)
    · simp [(hu z (hw' hz)).2]

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
